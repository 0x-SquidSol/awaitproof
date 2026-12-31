import Faucet.Right
import Faucet.Wrong
open Awaitproof

/-- Nothing given away yet, and no calls. -/
def start : World State Err := ⟨⟨0, 0⟩, []⟩

/-- `src/faucet.ts` never gives away more than `LIMIT`: with any number of calls at once, in any order, also if some of them fail or get lost. -/
theorem never_too_much {o : Options} {w : World State Err} (h : Reach (Right.request o) start w) : w.state.sent ≤ Right.LIMIT := by
  -- what holds whenever a call waits: what was sent has been counted, and the count is within the limit
  let G : State → Hold Unit → Prop := fun s _ => s.sent ≤ s.given ∧ s.given ≤ Right.LIMIT
  have one : ∀ s r, G s r → wp G (Right.request o) (fun _ => G) s r := by
    intro s r g
    simp only [Right.request, bind, Prog.bind, given, wp]
    split
    · simpa [Prog.anyOf, Prog.bind, wp] using g
    · simp only [Prog.bind, add, send, wp]
      intro answer s' after
      refine ⟨Hold.none, Hold.none_nonneg, ?_, fun s₂ r₂ g₂ => ?_⟩
      · simp only [G, Right.DROP, Right.LIMIT] at *
        rcases after with rfl | ⟨rfl, _⟩ <;> grind
      · cases answer <;> simpa [Prog.bind, wp] using g₂
  obtain ⟨_, _, sent, count⟩ := always G (fun _ _ _ _ g => g) one (by simp [G, Right.LIMIT]; decide) h
  exact Rat.le_trans sent count

/-- `wrong/faucet.ts` can give away more than `LIMIT`. Two calls at once are enough. -/
theorem too_much {o : Options} : ∃ w, Reach (Wrong.request o) start w ∧ w.state.sent > Wrong.LIMIT := by
  -- a call that sees 0 runs until it waits for the bank. Then the money has left, and nothing is counted.
  have go (sent : Rat) : ∃ rest, Run (Wrong.request o) ⟨0, sent⟩ ⟨0, sent + 60⟩ [] (some rest) := by
    have few : ¬ ((0 : Rat) + Wrong.DROP > Wrong.LIMIT) := by simp only [Wrong.DROP, Wrong.LIMIT]; grind
    simp only [Wrong.request, bind, Prog.bind, given]
    apply Exists.intro
    apply Run.act
    simp only [few, ↓reduceIte, Prog.bind, send]
    apply Run.await (b := Res.ok ())
    exact .inl rfl
  obtain ⟨a, first⟩ := go 0
  obtain ⟨b, second⟩ := go (0 + 60)
  refine ⟨_, .step (.step (.step (.step .start (.arrive _ _)) (.arrive _ _)) (.go _ _ [] [_] _ _ _ first)) (.go _ _ [a] [] _ _ _ second), ?_⟩
  simp only [Wrong.LIMIT]; grind

#print axioms never_too_much
#print axioms too_much
