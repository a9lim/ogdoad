//! The two-sided partizan loopy graph engine: [`LoopyPartizanGraph`], graph
//! algebra, stopper detection, and the exact-outcome solver.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::OnceLock;

use crate::games::Game;

use super::catalogue::{LoopyPartizanOutcome, LoopyWinner, PartizanOutcome};

/// The side whose move is next in a turn-expanded loopy graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoopyMover {
    /// Left is to move.
    Left,
    /// Right is to move.
    Right,
}

impl LoopyMover {
    fn other(self) -> Self {
        match self {
            Self::Left => Self::Right,
            Self::Right => Self::Left,
        }
    }
}

/// One vertex of the turn-expanded graph used by stopper detection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LoopyTurnState {
    /// Current graph node.
    pub node: usize,
    /// Player whose turn it is.
    pub mover: LoopyMover,
}

/// A reachable alternating cycle proving that a presented graph is not a stopper.
///
/// `cycle` is closed: its first state is repeated as its last state. Consecutive
/// states follow a legal move and alternate the mover.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct LoopyStopperWitness {
    /// Closed alternating cycle witnessing nontermination.
    pub cycle: Vec<LoopyTurnState>,
}

/// The result of testing a presented loopy graph for the stopper property.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoopyStopperStatus {
    /// Every play terminates.
    Stopper,
    /// A reachable alternating cycle permits infinite play.
    NonStopper {
        /// Cycle witnessing nontermination.
        witness: LoopyStopperWitness,
    },
}

/// A structural or resource error while constructing or combining partizan
/// loopy graphs.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum LoopyPartizanGraphError {
    /// Left and Right adjacency tables have different lengths.
    MismatchedNodeCounts {
        /// Number of Left adjacency rows.
        left: usize,
        /// Number of Right adjacency rows.
        right: usize,
    },
    /// An adjacency entry points outside the graph.
    InvalidEdge {
        /// Player whose move table contains the edge.
        mover: LoopyMover,
        /// Source node containing the edge.
        source: usize,
        /// Out-of-range target node.
        target: usize,
        /// Number of nodes in the graph.
        node_count: usize,
    },
    /// The selected root lies outside the graph.
    InvalidRoot {
        /// Requested root node.
        root: usize,
        /// Number of nodes in the graph.
        node_count: usize,
    },
    /// A reachable product graph would contain more than the allowed number of
    /// nodes. This is an operational resource signal, not a game-theory result.
    NodeBudgetExceeded {
        /// Maximum allowed reachable nodes.
        budget: u128,
    },
}

impl fmt::Display for LoopyPartizanGraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MismatchedNodeCounts { left, right } => write!(
                f,
                "left/right move tables must have the same number of positions: left has {left}, right has {right}"
            ),
            Self::InvalidEdge {
                mover,
                source,
                target,
                node_count,
            } => write!(
                f,
                "{mover:?} adjacency list out of range: node {source} contains target {target}, but the graph has {node_count} nodes"
            ),
            Self::InvalidRoot { root, node_count } => write!(
                f,
                "graph root {root} is out of range for a graph with {node_count} nodes"
            ),
            Self::NodeBudgetExceeded { budget } => write!(
                f,
                "reachable graph exceeds its {budget}-node budget"
            ),
        }
    }
}

impl std::error::Error for LoopyPartizanGraphError {}

/// A finite loopy partizan game graph. `left[v]` are Left's legal moves from
/// position `v`; `right[v]` are Right's legal moves. Cycles are allowed.
///
/// # Examples
///
/// ```
/// use ogdoad::games::{LoopyPartizanGraph, PartizanOutcome};
///
/// // on = {on|}: one node where Left can move to itself forever and Right has no move.
/// let on = LoopyPartizanGraph::new(vec![vec![0]], vec![vec![]]).unwrap();
/// assert_eq!(on.classify(0), Some(PartizanOutcome::L));
/// assert!(on.is_stopper(0).unwrap());
///
/// // on + off is a draw: neither player can force a finite win.
/// let sum = on.sum(0, &on.neg(), 0, 100).unwrap();
/// assert_eq!(sum.classify(0), Some(PartizanOutcome::Draw));
///
/// // Out-of-range edges and over-budget sums are errors, not panics.
/// assert!(LoopyPartizanGraph::new(vec![vec![1]], vec![vec![]]).is_err());
/// assert!(on.sum(0, &on.neg(), 0, 0).is_err());
/// ```
#[derive(Debug)]
pub struct LoopyPartizanGraph {
    left: Vec<Vec<usize>>,
    right: Vec<Vec<usize>>,
    outcomes: OnceLock<Vec<LoopyPartizanOutcome>>,
}

impl Clone for LoopyPartizanGraph {
    fn clone(&self) -> Self {
        let outcomes = OnceLock::new();
        if let Some(cached) = self.outcomes.get() {
            outcomes
                .set(cached.clone())
                .expect("fresh outcome cache accepts one value");
        }
        LoopyPartizanGraph {
            left: self.left.clone(),
            right: self.right.clone(),
            outcomes,
        }
    }
}

impl PartialEq for LoopyPartizanGraph {
    fn eq(&self, other: &Self) -> bool {
        self.left == other.left && self.right == other.right
    }
}

impl Eq for LoopyPartizanGraph {}

impl LoopyPartizanGraph {
    fn from_tables(left: Vec<Vec<usize>>, right: Vec<Vec<usize>>) -> Self {
        LoopyPartizanGraph {
            left,
            right,
            outcomes: OnceLock::new(),
        }
    }

    /// Build from explicit Left and Right adjacency lists.
    ///
    /// Both tables must have the same length and every edge target must name a
    /// node in that shared range.
    pub fn new(
        left: Vec<Vec<usize>>,
        right: Vec<Vec<usize>>,
    ) -> Result<LoopyPartizanGraph, LoopyPartizanGraphError> {
        if left.len() != right.len() {
            return Err(LoopyPartizanGraphError::MismatchedNodeCounts {
                left: left.len(),
                right: right.len(),
            });
        }
        let node_count = left.len();
        validate_edges(&left, LoopyMover::Left, node_count)?;
        validate_edges(&right, LoopyMover::Right, node_count)?;
        Ok(LoopyPartizanGraph::from_tables(left, right))
    }

    /// Build from move rules on positions `0..n`.
    pub fn from_rules<L, R>(
        n: usize,
        left_moves: L,
        right_moves: R,
    ) -> Result<LoopyPartizanGraph, LoopyPartizanGraphError>
    where
        L: Fn(usize) -> Vec<usize>,
        R: Fn(usize) -> Vec<usize>,
    {
        Self::new(
            (0..n).map(left_moves).collect(),
            (0..n).map(right_moves).collect(),
        )
    }

    /// Embed a finite short [`Game`] as an acyclic graph whose root is node `0`.
    ///
    /// Pointer-shared [`Game`] nodes remain shared graph nodes; duplicate option
    /// occurrences remain duplicate edges. Structurally equal but independently
    /// allocated games are not merged. The root is the first budgeted node, and
    /// each distinct shared node is counted when first discovered. Exactly
    /// `node_budget` nodes are allowed; failure exposes no partial graph.
    pub fn from_game(
        game: &Game,
        node_budget: u128,
    ) -> Result<LoopyPartizanGraph, LoopyPartizanGraphError> {
        if node_budget == 0 {
            return Err(LoopyPartizanGraphError::NodeBudgetExceeded {
                budget: node_budget,
            });
        }
        let mut left = vec![Vec::new()];
        let mut right = vec![Vec::new()];
        let mut queue = VecDeque::from([(0, game.clone())]);
        let mut indices = HashMap::from([(game.ptr_id(), 0)]);

        while let Some((node, position)) = queue.pop_front() {
            for option in position.left() {
                let target = discover_game_node(
                    option,
                    node_budget,
                    &mut indices,
                    &mut queue,
                    &mut left,
                    &mut right,
                )?;
                left[node].push(target);
            }
            for option in position.right() {
                let target = discover_game_node(
                    option,
                    node_budget,
                    &mut indices,
                    &mut queue,
                    &mut left,
                    &mut right,
                )?;
                right[node].push(target);
            }
        }

        Ok(LoopyPartizanGraph::from_tables(left, right))
    }

    /// Number of graph nodes.
    pub fn node_count(&self) -> usize {
        self.left.len()
    }

    /// Left's adjacency lists.
    pub fn left(&self) -> &[Vec<usize>] {
        &self.left
    }

    /// Right's adjacency lists.
    pub fn right(&self) -> &[Vec<usize>] {
        &self.right
    }

    /// Negation `-G`: retain the node set and swap Left's and Right's moves.
    pub fn neg(&self) -> LoopyPartizanGraph {
        LoopyPartizanGraph::from_tables(self.right.clone(), self.left.clone())
    }

    /// Build the reachable disjunctive product rooted at `(self_root, other_root)`.
    ///
    /// The returned root is node `0`. A move changes exactly one component along
    /// an edge belonging to the mover. The root counts as the first budgeted node;
    /// every other distinct reachable pair is counted when first discovered.
    /// Exactly `node_budget` nodes are allowed, and the first further discovery
    /// returns [`NodeBudgetExceeded`](LoopyPartizanGraphError::NodeBudgetExceeded)
    /// without exposing a partial graph.
    pub fn sum(
        &self,
        self_root: usize,
        other: &LoopyPartizanGraph,
        other_root: usize,
        node_budget: u128,
    ) -> Result<LoopyPartizanGraph, LoopyPartizanGraphError> {
        self.validate_root(self_root)?;
        other.validate_root(other_root)?;

        let mut pairs = Vec::new();
        let mut indices = HashMap::new();
        let mut left = Vec::new();
        let mut right = Vec::new();
        discover_product_node(
            (self_root, other_root),
            node_budget,
            &mut pairs,
            &mut indices,
            &mut left,
            &mut right,
        )?;

        let mut cursor = 0;
        while cursor < pairs.len() {
            let (first, second) = pairs[cursor];

            for &target in &self.left[first] {
                let product_target = discover_product_node(
                    (target, second),
                    node_budget,
                    &mut pairs,
                    &mut indices,
                    &mut left,
                    &mut right,
                )?;
                left[cursor].push(product_target);
            }
            for &target in &other.left[second] {
                let product_target = discover_product_node(
                    (first, target),
                    node_budget,
                    &mut pairs,
                    &mut indices,
                    &mut left,
                    &mut right,
                )?;
                left[cursor].push(product_target);
            }
            for &target in &self.right[first] {
                let product_target = discover_product_node(
                    (target, second),
                    node_budget,
                    &mut pairs,
                    &mut indices,
                    &mut left,
                    &mut right,
                )?;
                right[cursor].push(product_target);
            }
            for &target in &other.right[second] {
                let product_target = discover_product_node(
                    (first, target),
                    node_budget,
                    &mut pairs,
                    &mut indices,
                    &mut left,
                    &mut right,
                )?;
                right[cursor].push(product_target);
            }
            cursor += 1;
        }

        Ok(LoopyPartizanGraph::from_tables(left, right))
    }

    /// Exact two-sided loopy-partizan outcome of every position.
    pub fn outcomes(&self) -> &[LoopyPartizanOutcome] {
        self.outcomes
            .get_or_init(|| solve_partizan_outcomes(&self.left, &self.right))
            .as_slice()
    }

    /// The exact result from `root`, first with Left starting and then with Right.
    ///
    /// A player wins when they can force a finite win. If the starter cannot
    /// force a win but can prevent a loss, optimal play is a draw; infinite play
    /// is a draw, so each player chooses win over draw over loss. This is the
    /// nine-cell readout used by grundy's outcome doubles.
    ///
    /// The survival interpretation that the stopper-order projection uses is
    /// pinned to Aaron N. Siegel, *Combinatorial Game Theory*, GSM 146,
    /// Def. VI.1.8, p. 284 (survival), and Thm. VI.2.1, p. 290 (stopper order).
    pub fn outcome_pair(
        &self,
        root: usize,
    ) -> Result<LoopyPartizanOutcome, LoopyPartizanGraphError> {
        self.validate_root(root)?;
        Ok(self.outcomes()[root])
    }

    /// Test the presented graph rooted at `root` for the stopper property.
    ///
    /// Both possible initial movers are considered. A graph is a stopper exactly
    /// when neither root state can reach a directed cycle in the turn-expanded
    /// graph `(node, mover)`. A non-stopper includes a closed alternating cycle
    /// witness.
    pub fn stopper_status(
        &self,
        root: usize,
    ) -> Result<LoopyStopperStatus, LoopyPartizanGraphError> {
        self.validate_root(root)?;
        if let Some(witness) = self.alternating_cycle(root) {
            Ok(LoopyStopperStatus::NonStopper { witness })
        } else {
            Ok(LoopyStopperStatus::Stopper)
        }
    }

    /// Whether the presented graph rooted at `root` is a stopper.
    pub fn is_stopper(&self, root: usize) -> Result<bool, LoopyPartizanGraphError> {
        Ok(matches!(
            self.stopper_status(root)?,
            LoopyStopperStatus::Stopper
        ))
    }

    /// Classical partizan outcome classes where the exact two-sided outcome lies
    /// in the five-class image. Mixed loopy starter pairs (`tis`, `tisn`, …)
    /// return `None`.
    pub fn partizan_outcomes(&self) -> Vec<Option<PartizanOutcome>> {
        self.outcomes()
            .iter()
            .copied()
            .map(|o| o.partizan_class())
            .collect()
    }

    /// The classical class of position `v`, if it has one.
    pub fn classify(&self, v: usize) -> Option<PartizanOutcome> {
        self.outcomes().get(v).and_then(|o| o.partizan_class())
    }

    /// Positions whose exact starter pair contains a draw for at least one player
    /// to move.
    pub fn draw_set(&self) -> Vec<usize> {
        self.outcomes()
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(i, o)| o.has_draw().then_some(i))
            .collect()
    }

    /// Positions whose exact outcome is outside the classical five classes.
    pub fn nonclassical_set(&self) -> Vec<usize> {
        self.outcomes()
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(i, o)| o.partizan_class().is_none().then_some(i))
            .collect()
    }

    fn validate_root(&self, root: usize) -> Result<(), LoopyPartizanGraphError> {
        if root < self.node_count() {
            Ok(())
        } else {
            Err(LoopyPartizanGraphError::InvalidRoot {
                root,
                node_count: self.node_count(),
            })
        }
    }

    fn alternating_cycle(&self, root: usize) -> Option<LoopyStopperWitness> {
        let state_count = 2 * self.node_count();
        let mut colors = vec![0_u8; state_count];
        let mut parent = vec![None; state_count];

        for mover in [LoopyMover::Left, LoopyMover::Right] {
            let start = state(root, mover);
            if colors[start] != 0 {
                continue;
            }
            colors[start] = 1;
            let mut stack = vec![(start, 0_usize)];

            while let Some((current, next_edge)) = stack.last_mut() {
                let (node, turn) = state_parts(*current);
                let moves = match turn {
                    LoopyMover::Left => &self.left[node],
                    LoopyMover::Right => &self.right[node],
                };
                if *next_edge == moves.len() {
                    colors[*current] = 2;
                    stack.pop();
                    continue;
                }

                let target_node = moves[*next_edge];
                *next_edge += 1;
                let target = state(target_node, turn.other());
                match colors[target] {
                    0 => {
                        colors[target] = 1;
                        parent[target] = Some(*current);
                        stack.push((target, 0));
                    }
                    1 => {
                        let mut cycle = vec![*current];
                        while *cycle.last().unwrap() != target {
                            cycle
                                .push(parent[*cycle.last().unwrap()].expect(
                                    "a gray DFS ancestor on the active stack has a parent",
                                ));
                        }
                        cycle.reverse();
                        cycle.push(target);
                        return Some(LoopyStopperWitness {
                            cycle: cycle
                                .into_iter()
                                .map(|expanded| {
                                    let (node, mover) = state_parts(expanded);
                                    LoopyTurnState { node, mover }
                                })
                                .collect(),
                        });
                    }
                    _ => {}
                }
            }
        }
        None
    }
}

fn discover_game_node(
    game: &Game,
    node_budget: u128,
    indices: &mut HashMap<usize, usize>,
    queue: &mut VecDeque<(usize, Game)>,
    left: &mut Vec<Vec<usize>>,
    right: &mut Vec<Vec<usize>>,
) -> Result<usize, LoopyPartizanGraphError> {
    let key = game.ptr_id();
    if let Some(&node) = indices.get(&key) {
        return Ok(node);
    }
    if left.len() as u128 >= node_budget {
        return Err(LoopyPartizanGraphError::NodeBudgetExceeded {
            budget: node_budget,
        });
    }
    let node = left.len();
    indices.insert(key, node);
    left.push(Vec::new());
    right.push(Vec::new());
    queue.push_back((node, game.clone()));
    Ok(node)
}

fn validate_edges(
    adjacency: &[Vec<usize>],
    mover: LoopyMover,
    node_count: usize,
) -> Result<(), LoopyPartizanGraphError> {
    for (source, targets) in adjacency.iter().enumerate() {
        for &target in targets {
            if target >= node_count {
                return Err(LoopyPartizanGraphError::InvalidEdge {
                    mover,
                    source,
                    target,
                    node_count,
                });
            }
        }
    }
    Ok(())
}

fn discover_product_node(
    pair: (usize, usize),
    node_budget: u128,
    pairs: &mut Vec<(usize, usize)>,
    indices: &mut HashMap<(usize, usize), usize>,
    left: &mut Vec<Vec<usize>>,
    right: &mut Vec<Vec<usize>>,
) -> Result<usize, LoopyPartizanGraphError> {
    if let Some(&index) = indices.get(&pair) {
        return Ok(index);
    }
    if (pairs.len() as u128) >= node_budget {
        return Err(LoopyPartizanGraphError::NodeBudgetExceeded {
            budget: node_budget,
        });
    }
    let index = pairs.len();
    pairs.push(pair);
    indices.insert(pair, index);
    left.push(Vec::new());
    right.push(Vec::new());
    Ok(index)
}

fn state(v: usize, turn: LoopyMover) -> usize {
    2 * v
        + match turn {
            LoopyMover::Left => 0,
            LoopyMover::Right => 1,
        }
}

fn state_parts(s: usize) -> (usize, LoopyMover) {
    (
        s / 2,
        if s & 1 == 0 {
            LoopyMover::Left
        } else {
            LoopyMover::Right
        },
    )
}

fn owner_winner(turn: LoopyMover) -> LoopyWinner {
    match turn {
        LoopyMover::Left => LoopyWinner::Left,
        LoopyMover::Right => LoopyWinner::Right,
    }
}

fn opponent_winner(turn: LoopyMover) -> LoopyWinner {
    match turn {
        LoopyMover::Left => LoopyWinner::Right,
        LoopyMover::Right => LoopyWinner::Left,
    }
}

fn solve_partizan_outcomes(left: &[Vec<usize>], right: &[Vec<usize>]) -> Vec<LoopyPartizanOutcome> {
    let n = left.len();
    let states = 2 * n;
    let mut pred = vec![Vec::new(); states];
    let mut remaining = vec![0usize; states];
    for v in 0..n {
        remaining[state(v, LoopyMover::Left)] = left[v].len();
        remaining[state(v, LoopyMover::Right)] = right[v].len();
        for &w in &left[v] {
            let s = state(v, LoopyMover::Left);
            let t = state(w, LoopyMover::Right);
            pred[t].push(s);
        }
        for &w in &right[v] {
            let s = state(v, LoopyMover::Right);
            let t = state(w, LoopyMover::Left);
            pred[t].push(s);
        }
    }

    let mut label: Vec<Option<LoopyWinner>> = vec![None; states];
    let mut queue = VecDeque::new();

    for s in 0..states {
        if remaining[s] == 0 {
            let (_, turn) = state_parts(s);
            label[s] = Some(opponent_winner(turn));
            queue.push_back(s);
        }
    }

    while let Some(s) = queue.pop_front() {
        let winner = label[s].unwrap();
        for &p in &pred[s] {
            if label[p].is_some() {
                continue;
            }
            let (_, turn) = state_parts(p);
            if winner == owner_winner(turn) {
                label[p] = Some(winner);
                queue.push_back(p);
            } else {
                remaining[p] -= 1;
                if remaining[p] == 0 {
                    label[p] = Some(winner);
                    queue.push_back(p);
                }
            }
        }
    }

    (0..n)
        .map(|v| {
            LoopyPartizanOutcome::new(
                label[state(v, LoopyMover::Left)].unwrap_or(LoopyWinner::Draw),
                label[state(v, LoopyMover::Right)].unwrap_or(LoopyWinner::Draw),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::games::LoopyValue;

    fn graph(left: Vec<Vec<usize>>, right: Vec<Vec<usize>>) -> LoopyPartizanGraph {
        LoopyPartizanGraph::new(left, right).unwrap()
    }

    fn on() -> LoopyPartizanGraph {
        graph(vec![vec![0]], vec![vec![]])
    }

    #[test]
    fn outcome_analysis_is_cached() {
        let graph = on();
        let first = graph.outcomes().as_ptr();
        let second = graph.outcomes().as_ptr();
        assert_eq!(first, second);
    }

    fn off() -> LoopyPartizanGraph {
        graph(vec![vec![]], vec![vec![0]])
    }

    fn over() -> LoopyPartizanGraph {
        graph(vec![vec![1], vec![]], vec![vec![0], vec![]])
    }

    fn under() -> LoopyPartizanGraph {
        graph(vec![vec![0], vec![]], vec![vec![1], vec![]])
    }

    fn dud() -> LoopyPartizanGraph {
        graph(vec![vec![0]], vec![vec![0]])
    }

    fn zero() -> LoopyPartizanGraph {
        graph(vec![vec![]], vec![vec![]])
    }

    fn star() -> LoopyPartizanGraph {
        graph(vec![vec![1], vec![]], vec![vec![1], vec![]])
    }

    // root 0 = ± = {on|off}; node 1 = on; node 2 = off.
    fn plus_minus() -> LoopyPartizanGraph {
        graph(
            vec![vec![1], vec![1], vec![]],
            vec![vec![2], vec![], vec![2]],
        )
    }

    fn catalogue_graph(value: LoopyValue) -> Option<LoopyPartizanGraph> {
        Some(match value {
            LoopyValue::Zero => zero(),
            LoopyValue::Star => star(),
            LoopyValue::On => on(),
            LoopyValue::Off => off(),
            LoopyValue::Over => over(),
            LoopyValue::Under => under(),
            LoopyValue::PlusMinus => plus_minus(),
            LoopyValue::Dud => dud(),
            _ => return None,
        })
    }

    fn ones() -> LoopyPartizanGraph {
        // root 0 = {1 | root}; node 1 = {0 |}; node 2 = 0.
        graph(
            vec![vec![1], vec![2], vec![]],
            vec![vec![0], vec![], vec![]],
        )
    }

    #[test]
    fn constructor_rejects_malformed_adjacency() {
        assert_eq!(
            LoopyPartizanGraph::new(vec![vec![]], vec![]),
            Err(LoopyPartizanGraphError::MismatchedNodeCounts { left: 1, right: 0 })
        );
        assert_eq!(
            LoopyPartizanGraph::new(vec![vec![1]], vec![vec![]]),
            Err(LoopyPartizanGraphError::InvalidEdge {
                mover: LoopyMover::Left,
                source: 0,
                target: 1,
                node_count: 1,
            })
        );
        assert_eq!(
            LoopyPartizanGraph::new(vec![vec![]], vec![vec![2]]),
            Err(LoopyPartizanGraphError::InvalidEdge {
                mover: LoopyMover::Right,
                source: 0,
                target: 2,
                node_count: 1,
            })
        );
    }

    #[test]
    fn catalogue_graphs_have_the_pinned_outcome_pairs() {
        for (presented, expected) in [
            (on(), LoopyValue::On.outcome()),
            (off(), LoopyValue::Off.outcome()),
            (over(), LoopyValue::Over.outcome()),
            (under(), LoopyValue::Under.outcome()),
            (dud(), LoopyValue::Dud.outcome()),
            (plus_minus(), LoopyValue::PlusMinus.outcome()),
            (ones(), LoopyValue::On.outcome()),
        ] {
            assert_eq!(presented.outcome_pair(0).unwrap(), expected);
        }
    }

    /// Every closed catalogue sum must agree with the graph solver in context:
    /// equal values have equal outcomes after adding any third game. This is a
    /// necessary condition only, checked against every graph-backed tag.
    #[test]
    fn closed_catalogue_sums_match_the_solver_in_every_tested_context() {
        use LoopyValue::*;
        let tags = [Zero, Star, On, Off, Over, Under, PlusMinus, Dud];
        let outcome = |g: &LoopyPartizanGraph, h: &LoopyPartizanGraph| {
            g.sum(0, h, 0, 256).unwrap().outcome_pair(0).unwrap()
        };
        for a in tags {
            for b in tags {
                let Some(value) = a.add(&b) else { continue };
                let left = catalogue_graph(a)
                    .unwrap()
                    .sum(0, &catalogue_graph(b).unwrap(), 0, 64)
                    .unwrap();
                let right = catalogue_graph(value).expect("closed sums stay graph-backed");
                for context in tags {
                    let context = catalogue_graph(context).unwrap();
                    assert_eq!(
                        outcome(&left, &context),
                        outcome(&right, &context),
                        "{a} + {b} = {value} fails in a context"
                    );
                }
            }
        }
    }

    #[test]
    fn on_plus_plus_minus_is_not_on() {
        // Right moving first answers ± → off, and on + off is drawn.
        assert_eq!(
            on().sum(0, &plus_minus(), 0, 16)
                .unwrap()
                .outcome_pair(0)
                .unwrap(),
            LoopyPartizanOutcome::new(LoopyWinner::Left, LoopyWinner::Draw)
        );
        assert_ne!(LoopyValue::On.outcome().right_to_move, LoopyWinner::Draw);
    }

    #[test]
    fn graph_negation_swaps_over_and_under() {
        assert_eq!(over().neg(), under());
        assert_eq!(over().neg().neg(), over());
    }

    #[test]
    fn reachable_product_sums_are_outcome_commutative() {
        let catalogue = [on(), off(), over(), under(), dud(), ones()];
        for first in &catalogue {
            for second in &catalogue {
                let forward = first.sum(0, second, 0, 64).unwrap();
                let reverse = second.sum(0, first, 0, 64).unwrap();
                assert_eq!(
                    forward.outcome_pair(0).unwrap(),
                    reverse.outcome_pair(0).unwrap()
                );
            }
        }

        assert_eq!(
            on().sum(0, &off(), 0, 4).unwrap().outcome_pair(0),
            Ok(LoopyValue::Dud.outcome())
        );
        assert_eq!(
            over().sum(0, &under(), 0, 16).unwrap().outcome_pair(0),
            Ok(LoopyValue::Dud.outcome())
        );
    }

    #[test]
    fn product_budget_counts_distinct_pairs_at_discovery() {
        let zero = LoopyPartizanGraph::from_game(&Game::zero(), 1).expect("one-node zero");
        assert_eq!(
            over().sum(0, &zero, 0, 0),
            Err(LoopyPartizanGraphError::NodeBudgetExceeded { budget: 0 })
        );
        assert_eq!(
            over().sum(0, &zero, 0, 1),
            Err(LoopyPartizanGraphError::NodeBudgetExceeded { budget: 1 })
        );
        assert_eq!(over().sum(0, &zero, 0, 2).unwrap().node_count(), 2);
    }

    #[test]
    fn finite_embedding_supports_mixed_sums() {
        let finite_star =
            LoopyPartizanGraph::from_game(&Game::star(), 2).expect("two-node shared star DAG");
        assert_eq!(
            finite_star.outcome_pair(0).unwrap(),
            LoopyValue::Star.outcome()
        );
        let mixed = over().sum(0, &finite_star, 0, 16).unwrap();
        assert_eq!(mixed.outcome_pair(0).unwrap(), LoopyValue::Over.outcome());
    }

    #[test]
    fn finite_embedding_counts_distinct_shared_nodes_against_budget() {
        let dag = Game::nim_heap(26);
        assert_eq!(
            LoopyPartizanGraph::from_game(&dag, 26),
            Err(LoopyPartizanGraphError::NodeBudgetExceeded { budget: 26 })
        );
        assert_eq!(
            LoopyPartizanGraph::from_game(&dag, 27)
                .expect("nim heap has one shared node per heap size")
                .node_count(),
            27
        );
    }

    #[test]
    fn finite_embedding_preserves_only_pointer_sharing() {
        let shared = Game::zero();
        let shared_root = Game::new(vec![shared.clone(), shared.clone()], vec![shared.clone()]);
        let shared_graph = LoopyPartizanGraph::from_game(&shared_root, 2).unwrap();
        assert_eq!(shared_graph.node_count(), 2);
        assert_eq!(shared_graph.left[0], vec![1, 1]);
        assert_eq!(shared_graph.right[0], vec![1]);

        let distinct_root = Game::new(vec![Game::zero(), Game::zero()], vec![]);
        let distinct_graph = LoopyPartizanGraph::from_game(&distinct_root, 3).unwrap();
        assert_eq!(distinct_graph.node_count(), 3);
        assert_eq!(distinct_graph.left[0], vec![1, 2]);
    }

    #[test]
    fn stopper_detection_uses_alternating_turn_states() {
        assert!(over().is_stopper(0).unwrap());
        assert!(under().is_stopper(0).unwrap());
        assert!(ones().is_stopper(0).unwrap());
        assert!(!dud().is_stopper(0).unwrap());

        let sum = over().sum(0, &under(), 0, 16).unwrap();
        assert!(!sum.is_stopper(0).unwrap());
        let LoopyStopperStatus::NonStopper { witness } = sum.stopper_status(0).unwrap() else {
            panic!("over + under must carry a non-stopper witness");
        };
        assert_eq!(witness.cycle.first(), witness.cycle.last());
        assert!(witness.cycle.len() >= 3);
        for edge in witness.cycle.windows(2) {
            let (source, target) = (edge[0], edge[1]);
            assert_eq!(target.mover, source.mover.other());
            let moves = match source.mover {
                LoopyMover::Left => &sum.left[source.node],
                LoopyMover::Right => &sum.right[source.node],
            };
            assert!(moves.contains(&target.node));
        }
    }

    // This test-side oracle deliberately does not call the production retrograde
    // solver. It enumerates both players' memoryless strategies, plays each pair
    // to a terminal state or repeated turn-state, and applies the force-win
    // quantifiers directly, independently of the production solver.
    #[test]
    fn retrograde_matches_independent_strategy_oracle_on_seeded_small_graphs() {
        const GRAPH_COUNT: usize = 256;
        const MAX_NODES: usize = 4;
        const MAX_OUT_DEGREE: usize = 2;
        const SEED: u64 = 0x4f47_4841_4d03_500d;

        let mut rng = Lcg(SEED);
        for case in 0..GRAPH_COUNT {
            let node_count = 1 + rng.below(MAX_NODES);
            let left = random_adjacency(node_count, MAX_OUT_DEGREE, &mut rng);
            let right = random_adjacency(node_count, MAX_OUT_DEGREE, &mut rng);
            let presented = graph(left, right);
            let actual = presented.outcomes();
            for (root, outcome) in actual.iter().copied().enumerate() {
                assert_eq!(
                    outcome,
                    brute_force_outcome(&presented, root),
                    "oracle mismatch in seeded graph {case}, root {root}: {presented:?}"
                );
            }
        }
    }

    type Strategy = Vec<Option<usize>>;

    fn brute_force_outcome(graph: &LoopyPartizanGraph, root: usize) -> LoopyPartizanOutcome {
        let left_strategies = enumerate_strategies(graph.left());
        let right_strategies = enumerate_strategies(graph.right());
        LoopyPartizanOutcome::new(
            brute_force_starter(
                graph,
                root,
                LoopyMover::Left,
                &left_strategies,
                &right_strategies,
            ),
            brute_force_starter(
                graph,
                root,
                LoopyMover::Right,
                &left_strategies,
                &right_strategies,
            ),
        )
    }

    fn brute_force_starter(
        graph: &LoopyPartizanGraph,
        root: usize,
        starter: LoopyMover,
        left_strategies: &[Strategy],
        right_strategies: &[Strategy],
    ) -> LoopyWinner {
        let left_forces = left_strategies.iter().any(|left| {
            right_strategies.iter().all(|right| {
                play_strategies(graph, root, starter, left, right) == LoopyWinner::Left
            })
        });
        let right_forces = right_strategies.iter().any(|right| {
            left_strategies.iter().all(|left| {
                play_strategies(graph, root, starter, left, right) == LoopyWinner::Right
            })
        });
        assert!(!(left_forces && right_forces));
        match (left_forces, right_forces) {
            (true, false) => LoopyWinner::Left,
            (false, true) => LoopyWinner::Right,
            (false, false) => LoopyWinner::Draw,
            (true, true) => unreachable!(),
        }
    }

    fn enumerate_strategies(adjacency: &[Vec<usize>]) -> Vec<Strategy> {
        let mut strategies = vec![vec![None; adjacency.len()]];
        for (node, moves) in adjacency.iter().enumerate() {
            if moves.is_empty() {
                continue;
            }
            let mut expanded = Vec::with_capacity(strategies.len() * moves.len());
            for strategy in strategies {
                for &target in moves {
                    let mut choice = strategy.clone();
                    choice[node] = Some(target);
                    expanded.push(choice);
                }
            }
            strategies = expanded;
        }
        strategies
    }

    fn play_strategies(
        graph: &LoopyPartizanGraph,
        root: usize,
        starter: LoopyMover,
        left_strategy: &Strategy,
        right_strategy: &Strategy,
    ) -> LoopyWinner {
        let mut seen = vec![false; 2 * graph.node_count()];
        let mut node = root;
        let mut mover = starter;
        loop {
            let expanded = state(node, mover);
            if seen[expanded] {
                return LoopyWinner::Draw;
            }
            seen[expanded] = true;

            let (moves, strategy) = match mover {
                LoopyMover::Left => (&graph.left[node], left_strategy),
                LoopyMover::Right => (&graph.right[node], right_strategy),
            };
            if moves.is_empty() {
                return opponent_winner(mover);
            }
            node = strategy[node].expect("every non-terminal strategy chooses a move");
            mover = mover.other();
        }
    }

    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            self.0
        }

        fn below(&mut self, limit: usize) -> usize {
            (self.next() % limit as u64) as usize
        }
    }

    fn random_adjacency(
        node_count: usize,
        max_out_degree: usize,
        rng: &mut Lcg,
    ) -> Vec<Vec<usize>> {
        let max_degree = max_out_degree.min(node_count);
        (0..node_count)
            .map(|_| {
                let degree = rng.below(max_degree + 1);
                let mut targets: Vec<usize> = (0..node_count).collect();
                for i in (1..targets.len()).rev() {
                    let j = rng.below(i + 1);
                    targets.swap(i, j);
                }
                targets.truncate(degree);
                targets
            })
            .collect()
    }
}
