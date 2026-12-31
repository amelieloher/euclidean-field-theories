module

public import SigmaModel.Proofs.Moves.ReflectedIsolate.States
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# CompactReflectedIsolate (P2:L1190–1209)

Each copy increment matches the corresponding unshifted returning copy. The
four signed rectangle increments cancel all but the original-original copy.
-/

public section

open scoped BigOperators
open SigmaModel.Compact

namespace SigmaModel.ReflectedIsolate

variable {R n : ℕ} [NeZero R] (H : Geometry R) (Q : Inputs H n)

structure Energy (Q : Inputs H n) where
  G : Config (Site R R) n → ℝ
  C : ℝ
  rate : ℝ
  agreement : IncrementMatch true Q.τ C rate H.s G G

variable (E : Energy H Q)

noncomputable def budget : ℝ := E.C * H.offsets.card * Real.exp (-E.rate * H.s)

noncomputable def basicIncrement (I : Half) : ℝ :=
  E.G (state H Q (false,false) {I}) - E.G (state H Q (false,false) ∅)

private theorem insert_increment (S I : Half) (T : Finset Half) (hI : I ∉ T) :
    |(E.G (state H Q S (insert I T)) - E.G (state H Q S T)) -
      basicIncrement H Q E (unionHalf S I)| ≤ budget H Q E := by
  classical
  let B := unionHalf S I
  have h₀ := state_match H Q S I T ∅ (by simp [hI])
  have h₁ := state_match H Q S I (insert I T) {B} (by simp [B])
  have h := E.agreement (copySet H S I) (copySet H (false,false) B) H.s le_rfl
    (copyMatch H S I) rfl (state H Q S T) (state H Q S (insert I T))
    (state H Q (false,false) ∅) (state H Q (false,false) {B})
    (state_chart H Q S T) (state_chart H Q S (insert I T))
    (state_chart H Q (false,false) ∅) (state_chart H Q (false,false) {B})
    (state_insert_out H Q S I T)
    (fun x hx => by simpa only [Finset.insert_empty] using
      state_insert_out H Q (false,false) B ∅ x hx) h₀ h₁
  simpa only [basicIncrement, budget, copySet, Finset.card_map] using h

private theorem sum_increment (S : Half) (T : Finset Half) :
    |E.G (state H Q S T) - E.G (state H Q S ∅) -
      ∑ I ∈ T, basicIncrement H Q E (unionHalf S I)| ≤ (T.card : ℝ) * budget H Q E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert I T hI ih =>
    have h := insert_increment H Q E S I T hI
    rw [Finset.sum_insert hI, Finset.card_insert_of_notMem hI, Nat.cast_add, Nat.cast_one]
    have he : E.G (state H Q S (insert I T)) - E.G (state H Q S ∅) -
        (basicIncrement H Q E (unionHalf S I) + ∑ J ∈ T,
          basicIncrement H Q E (unionHalf S J)) =
      ((E.G (state H Q S (insert I T)) - E.G (state H Q S T)) -
        basicIncrement H Q E (unionHalf S I)) +
      (E.G (state H Q S T) - E.G (state H Q S ∅) -
        ∑ J ∈ T, basicIncrement H Q E (unionHalf S J)) := by ring
    rw [he]
    calc
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ budget H Q E + (T.card : ℝ) * budget H Q E := add_le_add h ih
      _ = _ := by ring

private theorem original_agreement (T : Finset Half) :
    (copyMatch H (false,false) (false,false)).agree (state H Q (false,false) T)
      (if (false,false) ∈ T then Q.q' else Q.q) := by
  classical
  intro x
  let z := (copyNeighbourhood H (false,false) (false,false) H.s).symm x
  have hx : copyEquiv H.a H.m (false,false) (false,false) z.val = x.val :=
    congrArg Subtype.val ((copyNeighbourhood H (false,false) (false,false)
      H.s).apply_symm_apply x)
  have hi := offset_near H (r := H.s) (by omega) z.property
  have hf : folded H (false,false) x.val = x.val := by
    have h := fold_copy H (false,false) (false,false) z.val ⟨hi.2.1.le,hi.2.2.2.le⟩
    rw [hx, ← copyEquiv_original H.a z.val H.m, hx] at h
    exact h
  have he : ((copyMatch H (false,false) (false,false)).equiv x).val = x.val := hx
  rw [he, state_near H Q (false,false) (false,false) T H.s (by omega) _ x.property, hf]
  split <;> rfl

private theorem original_increment :
    |basicIncrement H Q E (false,false) - (E.G Q.q' - E.G Q.q)| ≤ budget H Q E := by
  have h₀ := original_agreement H Q ∅
  have h₁ := original_agreement H Q {(false,false)}
  simp only [Finset.notMem_empty, ite_false, Finset.mem_singleton, ite_true] at h₀ h₁
  have h := E.agreement (copySet H (false,false) (false,false))
    (copySet H (false,false) (false,false)) H.s le_rfl
    (copyMatch H (false,false) (false,false)) rfl
    (state H Q (false,false) ∅) (state H Q (false,false) {(false,false)}) Q.q Q.q'
    (state_chart H Q (false,false) ∅) (state_chart H Q (false,false) {(false,false)})
    Q.chart_q Q.chart_q'
    (fun x hx => by simpa only [Finset.insert_empty] using
      state_insert_out H Q (false,false) (false,false) ∅ x hx) Q.agree h₀ h₁
  simpa only [basicIncrement, budget, copySet, Finset.card_map] using h

private theorem reflectionTerm_increment (t : ℝ) (S : Finset (Fin 2)) :
    reflectionTerm E.G Q.q' H.a H.m t S - reflectionTerm E.G Q.q H.a H.m t S =
      E.G (state H Q (decide (0 ∈ S),decide (1 ∈ S)) Finset.univ) -
        E.G (state H Q (decide (0 ∈ S),decide (1 ∈ S)) ∅) := by
  let p₁ := reflectedAxis H.a.1 H.m (decide (0 ∈ S))
  let p₂ := reflectedAxis H.a.2 H.m (decide (1 ∈ S))
  let h₁ := held H.a.1 H.m
  let h₂ := held H.a.2 H.m
  have he₀ : Q.q (h₁,h₂) = Q.q' (h₁,h₂) :=
    Q.agree _ (fun h => (base_ne_held H _ h).1 rfl)
  have he₁ : (fun x : Site R R => Q.q (p₁ x.1,h₂)) =
      fun x => Q.q' (p₁ x.1,h₂) := by
    funext x
    exact Q.agree _ (fun h => (base_ne_held H _ h).2 rfl)
  have he₂ : (fun x : Site R R => Q.q (h₁,p₂ x.2)) =
      fun x => Q.q' (h₁,p₂ x.2) := by
    funext x
    exact Q.agree _ (fun h => (base_ne_held H _ h).1 rfl)
  change (E.G (fun x => Q.q' (p₁ x.1,p₂ x.2)) - E.G (fun _ => Q.q' (h₁,h₂)) -
    t * (E.G (fun x => Q.q' (p₁ x.1,h₂)) - E.G (fun _ => Q.q' (h₁,h₂))) -
    t * (E.G (fun x => Q.q' (h₁,p₂ x.2)) - E.G (fun _ => Q.q' (h₁,h₂)))) -
    (E.G (fun x => Q.q (p₁ x.1,p₂ x.2)) - E.G (fun _ => Q.q (h₁,h₂)) -
    t * (E.G (fun x => Q.q (p₁ x.1,h₂)) - E.G (fun _ => Q.q (h₁,h₂))) -
    t * (E.G (fun x => Q.q (h₁,p₂ x.2)) - E.G (fun _ => Q.q (h₁,h₂)))) = _
  rw [he₁,he₂,he₀,state_univ,state_empty]
  change _ = E.G (fun x => Q.q' (p₁ x.1,p₂ x.2)) -
    E.G (fun x => Q.q (p₁ x.1,p₂ x.2))
  ring

private noncomputable def delta (S : Half) : ℝ :=
  E.G (state H Q S Finset.univ) - E.G (state H Q S ∅)

private theorem sum_four (f : Half → ℝ) :
    ∑ I, f I = f (false,false) + f (false,true) + f (true,false) + f (true,true) := by
  have hu : (Finset.univ : Finset Half) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  rw [hu]
  simp [add_assoc]

private theorem delta_estimate (S : Half) :
    |delta H Q E S -
      (basicIncrement H Q E (unionHalf S (false,false)) +
       basicIncrement H Q E (unionHalf S (false,true)) +
       basicIncrement H Q E (unionHalf S (true,false)) +
       basicIncrement H Q E (unionHalf S (true,true)))| ≤ 4 * budget H Q E := by
  have h := sum_increment H Q E S Finset.univ
  rw [sum_four] at h
  simpa [delta, Fintype.card_prod] using h

private theorem energy_delta (t : ℝ) :
    reflectedEnergy E.G Q.q' H.a H.m t - reflectedEnergy E.G Q.q H.a H.m t =
      delta H Q E (false,false) - delta H Q E (false,true)/2 -
      delta H Q E (true,false)/2 + delta H Q E (true,true)/4 := by
  unfold reflectedEnergy
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, reflectionTerm_increment H Q E]
  change (∑ S : Finset (Fin 2), (- (1/2 : ℝ))^S.card *
    delta H Q E (decide (0 ∈ S),decide (1 ∈ S))) = _
  have hu : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅,{0},{1},{0,1}} := by decide
  have h₀ : (∅ : Finset (Fin 2)) ∉ ({ {0},{1},{0,1} } : Finset (Finset (Fin 2))) :=
    by decide
  have h₁ : ({0} : Finset (Fin 2)) ∉ ({ {1},{0,1} } : Finset (Finset (Fin 2))) :=
    by decide
  have h₂ : ({1} : Finset (Fin 2)) ∉ ({ {0,1} } : Finset (Finset (Fin 2))) :=
    by decide
  rw [hu, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_insert h₂,
    Finset.sum_singleton]
  norm_num
  ring

private theorem isolate (t : ℝ) :
    |reflectedEnergy E.G Q.q' H.a H.m t - reflectedEnergy E.G Q.q H.a H.m t -
      (E.G Q.q' - E.G Q.q)| ≤ 10 * budget H Q E := by
  have h₀ := abs_le.mp (delta_estimate H Q E (false,false))
  have h₁ := abs_le.mp (delta_estimate H Q E (false,true))
  have h₂ := abs_le.mp (delta_estimate H Q E (true,false))
  have h₃ := abs_le.mp (delta_estimate H Q E (true,true))
  have h₄ := abs_le.mp (original_increment H Q E)
  simp only [unionHalf, Bool.false_or, Bool.true_or] at h₀ h₁ h₂ h₃
  rw [energy_delta H Q E t, abs_le]
  constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

end SigmaModel.ReflectedIsolate

namespace SigmaModel

open ReflectedIsolate

theorem CompactReflectedIsolate.proof : CompactReflectedIsolate.Stmt := by
  intro n _ C rate hC _
  refine ⟨10*C, by positivity, ?_⟩
  intro R m s s₀ inst hm hR hs τ hτ G hG a A q q' hA hq hq' hagree t _ _
  let H := geometryOfCore a m s hm hR A hA
  have hb : copySet H (false,false) (false,false) = A := geometryOfCore_base _ _ _ _ _ _ _
  let Q : Inputs H n := ⟨τ,hτ,q,q',hq,hq', by simpa only [hb] using hagree⟩
  let E : Energy H Q := ⟨G,C,rate, by
    intro B B' r hr M hM
    exact hG B B' r (hs.trans hr) M hM⟩
  have hc : H.offsets.card = A.card := by
    rw [← hb, copySet, Finset.card_map]
  have h := isolate H Q E t
  change |reflectedEnergy G q' a m t - reflectedEnergy G q a m t - (G q' - G q)| ≤
    10 * (C * H.offsets.card * Real.exp (-rate * s)) at h
  rw [hc] at h
  convert h using 1
  ring

end SigmaModel
