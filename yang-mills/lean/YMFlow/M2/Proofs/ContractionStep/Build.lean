module

public import YMFlow.M2.Proofs.ContractionStep.Flow
import YMFlow.Lib.Misc.Misc09

/-!
# p.contraction: the weakly local action `remWL` of the remainder of a level

With the group functions `g_i` of x.remainder (`Remainder.Terms`): the base functions of the orbits are
`G τ = g_{(τ,0)}`, and `g_{(τ,y)} = G τ ∘ θ_y` (`exp` is onto). The weakly local action has the functions
`aFun` of `WL`; its derivatives are the sums of the termwise derivatives of `𝓡_m`, and (e.decay) is
(e.everyfield) of x.remainder with the same constants.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

instance (F : Flow K) (m q : ℕ) : Countable (TIdx F m q) := by
  unfold TIdx; infer_instance

/-- `s = β_m^{-1/2}`. -/
def sF (F : Flow K) (m : ℕ) : ℝ := F.βs m ^ (-(1 : ℝ) / 2)

theorem sF_ne (F : Flow K) {m : ℕ} (hm : F.Def m) : sF F m ≠ 0 :=
  (Real.rpow_pos_of_pos (by linarith [(@Lib.Misc.three_le_beta _ _ _ F _ hm)]) _).ne'

section Build

variable (hT : M2.Remainder.Terms N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c' : ℝ}
  {Cj' : ℕ → ℝ} (W : Fin (q + 1) → LocalAction N c' Cj')

/-- The group functions of the terms (x.remainder, `Terms`). -/
def gT : F.RemIdx m q → Field ℤ (SU N) → ℝ := Classical.choose (hT q c' Cj' F m hm W)

theorem gT_spec :
    (∀ i A, F.remTerm m hm q W i A = gT hT F m hm W i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) ∧
      (∀ i, GaugeInv (gT hT F m hm W i)) ∧
      (∀ i, ∃ X : Finset (Link ℤ), DependsOn (gT hT F m hm W i) (X : Set (Link ℤ)) ∧
        IsCk 6 (gT hT F m hm W i) X) ∧
      (∀ U V : Field ℤ (SU N), FinDiff U V → Summable fun i => gT hT F m hm W i V - gT hT F m hm W i U) ∧
      ∀ (Θ : Sym ℤ) (U V : Field ℤ (SU N)), FinDiff U V →
        ∑' i, (gT hT F m hm W i (Θ.pull V) - gT hT F m hm W i (Θ.pull U)) =
          ∑' i, (gT hT F m hm W i V - gT hT F m hm W i U) :=
  Classical.choose_spec (hT q c' Cj' F m hm W)

/-- The base function of an orbit. -/
def GT (τ : TIdx F m q) : Field ℤ (SU N) → ℝ := gT hT F m hm W ((remEquiv F m q).symm (τ, 0))

/-- A finite set of links on which the base function depends. -/
def YT (τ : TIdx F m q) : Finset (Link ℤ) :=
  Classical.choose ((gT_spec hT F m hm W).2.2.1 ((remEquiv F m q).symm (τ, 0)))

theorem YT_spec (τ : TIdx F m q) :
    DependsOn (GT hT F m hm W τ) (YT hT F m hm W τ : Set (Link ℤ)) ∧ IsCk 6 (GT hT F m hm W τ) (YT hT F m hm W τ) :=
  Classical.choose_spec ((gT_spec hT F m hm W).2.2.1 ((remEquiv F m q).symm (τ, 0)))

theorem gT_symm (p : TIdx F m q × Pt ℤ) :
    gT hT F m hm W ((remEquiv F m q).symm p) = fun V => GT hT F m hm W p.1 (translate p.2 V) := by
  funext V
  choose L hL using (expSU_surjective (N := N))
  have hs := sF_ne F hm
  set A : Field ℤ (Lie N) := fun e => (sF F m)⁻¹ • L (V e)
  have hA : ∀ y : Pt ℤ, expField (F.βs m ^ (-(1 : ℝ) / 2) • translate y A) = translate y V := fun y => by
    funext e
    simp only [expField, translate, Pi.smul_apply, A, smul_smul, sF] at hs ⊢
    rw [mul_inv_cancel₀ hs, one_smul, hL]
  have h0 : expField (F.βs m ^ (-(1 : ℝ) / 2) • A) = V := by
    have := hA 0
    rwa [translate_zero', translate_zero'] at this
  calc gT hT F m hm W ((remEquiv F m q).symm p) V
      = gT hT F m hm W ((remEquiv F m q).symm p) (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) := by rw [h0]
    _ = F.remTerm m hm q W ((remEquiv F m q).symm p) A := ((gT_spec hT F m hm W).1 _ _).symm
    _ = F.remTerm m hm q W ((remEquiv F m q).symm (p.1, 0)) (translate p.2 A) := remTerm_translate _ _ _ _ _ _
    _ = GT hT F m hm W p.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • translate p.2 A)) := (gT_spec hT F m hm W).1 _ _
    _ = GT hT F m hm W p.1 (translate p.2 V) := by rw [hA]

theorem remTerm_eq_rT (p : TIdx F m q × Pt ℤ) :
    F.remTerm m hm q W ((remEquiv F m q).symm p) = rT (sF F m) (GT hT F m hm W) p := by
  funext A
  rw [(gT_spec hT F m hm W).1, gT_symm]
  rfl

theorem GT_dep : ∀ τ, DependsOn (GT hT F m hm W τ) (YT hT F m hm W τ : Set (Link ℤ)) :=
  fun τ => (YT_spec hT F m hm W τ).1

/-- The functions `a_X` of the remainder. -/
def aR : Finset (Link ℤ) → Field ℤ (SU N) → ℝ := aFun (sF F m) (GT hT F m hm W) (YT hT F m hm W)

theorem aR_symm (Θ : Sym ℤ) (U V : Field ℤ (SU N)) (hUV : FinDiff U V) :
    ∑' t : Pt ℤ × Finset (Link ℤ),
        (aR hT F m hm W t.2 (translate t.1 (Θ.pull V)) - aR hT F m hm W t.2 (translate t.1 (Θ.pull U))) =
      ∑' t : Pt ℤ × Finset (Link ℤ),
        (aR hT F m hm W t.2 (translate t.1 V) - aR hT F m hm W t.2 (translate t.1 U)) := by
  have hconv : ∀ W₁ W₂ : Field ℤ (SU N), ∑' t : Pt ℤ × Finset (Link ℤ),
      (aR hT F m hm W t.2 (translate t.1 W₂) - aR hT F m hm W t.2 (translate t.1 W₁)) =
        ∑' i, (gT hT F m hm W i W₂ - gT hT F m hm W i W₁) := by
    intro W₁ W₂
    unfold aR
    rw [tsum_aFun_diff (GT_dep hT F m hm W) (sF_ne F hm),
      ← (remEquiv F m q).symm.tsum_eq (fun i => gT hT F m hm W i W₂ - gT hT F m hm W i W₁)]
    simp only [gT_symm]
  rw [hconv, hconv]
  exact (gT_spec hT F m hm W).2.2.2.2 Θ U V hUV

theorem dirDerivSup_const {r : Field ℤ (Lie N) → ℝ} (hr : DependsOn r (∅ : Set (Link ℤ))) {j : ℕ}
    (hj : j ≠ 0) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) : dirDerivSup r A es = 0 := by
  unfold dirDerivSup
  simp [dirDeriv_of_dependsOn_empty hr hj]

/-- (e.decay) for `aR` from (e.everyfield) for the terms of `𝓡_m`. -/
theorem aR_hasDecay {c C : ℝ} (h : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W)) :
    HasDecayOf (aR hT F m hm W) (F.βs m) c C := by
  intro j' hj' A e R hR
  have hβ : sF F m = F.βs m ^ (-(1 : ℝ) / 2) := rfl
  unfold aR
  rw [tsum_cond_wlTerm (GT_dep hT F m hm W) hβ
    (fun X => e ∈ X ∧ ∃ f ∈ X, R ≤ (ldist e f : ℝ))
    (fun r => ∑' es : Fin j' → Link ℤ, dirDerivSup r A (Fin.cons e es : Fin (j' + 1) → Link ℤ))
    fun r hr => by simp [dirDerivSup_const hr]]
  have hiff : ∀ p : TIdx F m q × Pt ℤ,
      (e ∈ shiftLinks p.2 (Dset (sF F m) (GT hT F m hm W) (YT hT F m hm W) p.1) ∧
        ∃ f ∈ shiftLinks p.2 (Dset (sF F m) (GT hT F m hm W) (YT hT F m hm W) p.1), R ≤ (ldist e f : ℝ)) ↔
      (DependsOnLink (F.remTerm m hm q W ((remEquiv F m q).symm p)) e ∧
        ∃ f, DependsOnLink (F.remTerm m hm q W ((remEquiv F m q).symm p)) f ∧ R ≤ (ldist e f : ℝ)) := by
    intro p
    simp only [mem_shift_Dset_iff (GT_dep hT F m hm W), ← remTerm_eq_rT hT F m hm W]
  set E := Equiv.subtypeEquiv (p := fun p : TIdx F m q × Pt ℤ =>
      e ∈ shiftLinks p.2 (Dset (sF F m) (GT hT F m hm W) (YT hT F m hm W) p.1) ∧
        ∃ f ∈ shiftLinks p.2 (Dset (sF F m) (GT hT F m hm W) (YT hT F m hm W) p.1), R ≤ (ldist e f : ℝ))
    (q := fun i => DependsOnLink (F.remTerm m hm q W i) e ∧
        ∃ f, DependsOnLink (F.remTerm m hm q W i) f ∧ R ≤ (ldist e f : ℝ)) (remEquiv F m q).symm hiff
  have hb := h.2 A e R hR j' (by omega)
  unfold everyFieldSumFam at hb
  set g : {i : F.RemIdx m q // DependsOnLink (F.remTerm m hm q W i) e ∧
        ∃ f, DependsOnLink (F.remTerm m hm q W i) f ∧ R ≤ (ldist e f : ℝ)} → ℝ≥0∞ := fun i =>
    ∑' es : Fin j' → Link ℤ, dirDerivSup (F.remTerm m hm q W i.1) A (Fin.cons e es : Fin (j' + 1) → Link ℤ)
  calc _ = ∑' p, g (E p) := by
        refine tsum_congr fun p => ?_
        simp only [g, E, Equiv.subtypeEquiv_apply]
        rw [remTerm_eq_rT]
    _ = ∑' i, g i := E.tsum_eq g
    _ ≤ _ := hb
    _ = _ := by rw [neg_div]

end Build

end YMFlow.M2.Proofs.ContractionStep
