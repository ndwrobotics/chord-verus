use vstd::prelude::*;
use crate::hosts::*;

verus!{

ghost struct SpecState<'a> {
    history: Seq<&'a Host>
}

spec fn spec_init(s: SpecState) -> bool{
    s.history.len() == 1
}

spec fn spec_next(s_old: SpecState, s_new: SpecState) -> bool{
    exists |actor: Host| s_new.history == s_old.history.push(&actor)
}

}
