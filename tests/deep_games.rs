//! `Game` values nested past the native stack.
//!
//! A `Game` is a recursive tree, so building, measuring, comparing, or dropping
//! a deep one recurses on the native stack and aborts the process. The probe has
//! its own test binary for that reason, and is ignored until the traversals are
//! iterative; `docs/ROADMAP.md` ("host-independent game depth") tracks the work.
//!
//! ```sh
//! cargo test -p ogdoad --test deep_games -- --ignored
//! ```

use ogdoad::games::Game;

#[test]
#[ignore = "aborts on native stack overflow: Game traversals are recursive"]
fn deeply_nested_game_values_do_not_overflow_the_native_stack() {
    let deep = Game::integer(1_000_000);
    assert_eq!(deep.birthday(), 1_000_000);
    assert!(Game::zero().le(&deep));
    drop(deep);
}
