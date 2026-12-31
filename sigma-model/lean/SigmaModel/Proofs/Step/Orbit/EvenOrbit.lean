module

public import SigmaModel.Proofs.Step.Orbit.EvenTaylor
public import SigmaModel.Proofs.Step.Orbit.HessianJet
public import SigmaModel.Proofs.Step.Orbit.Composition

/-! The low deterministic jet bound after even Taylor expansion and square cancellation
(L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Set

theorem even_orbit_budget {D E F I : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (hr : r ≤ 4) (f : E → F) (W : Set E) (S : Finset I)
    (a b c : I → D → E) (x : D) (H : E →L[ℝ] E →L[ℝ] F) {t A B : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : ∀ z ∈ W, segment ℝ 0 z ⊆ W) (h0W : (0 : E) ∈ W)
    (hf : ∀ z ∈ W, ContDiffAt ℝ 4 f z)
    (hb₄ : ∀ z ∈ W, ‖iteratedFDeriv ℝ 4 f z‖ ≤ B)
    (h0 : f 0 = 0) (he : (fun z => f (-z)) =ᶠ[nhds 0] f)
    (hsym : ∀ (v : Fin 2 → E) (σ : Equiv.Perm (Fin 2)),
      iteratedFDeriv ℝ 2 f 0 (v ∘ σ) = iteratedFDeriv ℝ 2 f 0 v)
    (hH : ∀ z, H z z = iteratedFDeriv ℝ 2 f 0 (fun _ => z))
    (ha : ∀ i ∈ S, LiftFlatScore.JetAt r (a i) x (A * t))
    (hb : ∀ i ∈ S, LiftFlatScore.JetAt r (b i) x (A * t ^ 2))
    (hc : ∀ i ∈ S, LiftFlatScore.JetAt r (c i) x (A * t ^ 3))
    (hpath : ∀ i ∈ S, a i x + b i x + c i x ∈ W)
    (h₁ : ∀ z, ∑ i ∈ S, H (a i z) (a i z) = 0)
    (h₂ : ∀ z, ∑ i ∈ S, H (a i z) (b i z) = 0)
    (h₃ : ∀ z, ∑ i ∈ S, H (b i z) (a i z) = 0) :
    let Q := ∑ k ∈ Finset.range (r + 1), (Fintype.card (OrderedFinpartition k) : ℝ)
    LiftFlatScore.JetAt r (fun z => ∑ i ∈ S, f (a i z + b i z + c i z)) x
      (S.card * (Q * B * (3 * A) ^ 4 + 3 * 2 ^ r * ‖H‖ * A ^ 2) * t ^ 4) := by
  classical
  intro Q
  let g (i : I) (z : D) := a i z + b i z + c i z
  let R (z : E) := f z - (1 / 2 : ℝ) • H z z
  have hR (z : E) (hz : z ∈ W) : ContDiffAt ℝ r R z :=
    (hf z hz |>.of_le (by exact_mod_cast hr)).sub
      (((H.contDiff.contDiffAt.comp z contDiffAt_id).clm_apply contDiffAt_id).const_smul _)
  have hbR : ∀ j ≤ 4, ∀ z ∈ W,
      ‖iteratedFDeriv ℝ j R z‖ ≤ B * ‖z‖ ^ (4 - j) := by
    simpa only [R, hH] using even_quadratic_remainder hW h0W hf hB hb₄ h0 he hsym
  have ht₂ : t ^ 2 ≤ t := by simpa [pow_two] using mul_le_of_le_one_right ht ht1
  have ht₃ : t ^ 3 ≤ t := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg ht 2) ht1).trans ht₂
  have hg (i : I) (hi : i ∈ S) : LiftFlatScore.JetAt r (g i) x (3 * A * t) :=
    (((ha i hi).add (hb i hi)).add (hc i hi)).mono
      (by nlinarith [mul_le_mul_of_nonneg_left ht₂ hA, mul_le_mul_of_nonneg_left ht₃ hA])
  have hcomp (i : I) (hi : i ∈ S) :
      LiftFlatScore.JetAt r (fun z => R (g i z)) x (Q * B * (3 * A) ^ 4 * t ^ 4) := by
    have hgi := hg i hi
    have hn : ‖g i x‖ ≤ 3 * A * t := by
      simpa only [norm_iteratedFDeriv_zero] using hgi.norm_le 0 (Nat.zero_le r)
    refine ⟨(hR (g i x) (hpath i hi)).comp x hgi.smooth, fun j hj => ?_⟩
    have h := LiftFlatScore.JetAt.comp_vanishing hr hgi.smooth (hR _ (hpath i hi))
      (fun k hk _ => hgi.norm_le k hk) (fun k hk => (hbR k (hk.trans hr) _ (hpath i hi)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hB)) j hj
    refine h.trans ?_
    have hQ : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ Q := by
      dsimp [Q]
      exact Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
        (fun k _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ Q * B * (3 * A * t) ^ 4 := by gcongr
      _ = _ := by ring
  have hquadratic := hessian_jet_fourth_order r H S a b c a b c x ht ht1 hA
    ha hb hc ha hb hc h₁ h₂ h₃
  have hsum := LiftFlatScore.JetAt.sum S hcomp
  have hsum' : LiftFlatScore.JetAt r (fun z => ∑ i ∈ S, R (g i z)) x
      (S.card * (Q * B * (3 * A) ^ 4 * t ^ 4)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
  have hEq : (fun z => ∑ i ∈ S, f (g i z)) =
      fun z => (∑ i ∈ S, R (g i z)) + (1 / 2 : ℝ) • ∑ i ∈ S, H (g i z) (g i z) := by
    funext z
    simp only [R, Finset.sum_sub_distrib, ← Finset.smul_sum, sub_add_cancel]
  change LiftFlatScore.JetAt r (fun z => ∑ i ∈ S, f (g i z)) x _
  rw [hEq]
  refine (hsum'.add (hquadratic.smul (1 / 2 : ℝ))).mono ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring_nf
  exact le_rfl

end SigmaModel.Orbit
