module

public import YMFlow.Lib.Haar.PJ1
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.PJ1
public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.OneStep.XM1
public import YMFlow.M2.Proofs.BackstepM.Num5

/-!
# BackstepM, helper: the setting of Section 9 at the level `m'` (Step 1)

For `β_m` large the data `D = 10`, `o = 0`, the cube `Y` of radius `R = ⌈(log β_m)^6⌉`, the tree gauge of `Y` and
the event `𝒰` that `|U_{m'+1}(p)| ≤ β_{m'+1}^{-1/2} (log β_{m'+1})^2` for the plaquettes of `Y` satisfy (e.event),
`P[𝒰ᶜ] ≤ exp(-c(log β_m)^4)`, and on `𝒰` the coarse field `B` is `ϱ B_{m'+1}` (12:149-151).
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open Filter MeasureTheory YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.Haar
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- What the setting of Step 1 satisfies. -/
structure IsGood (F : Flow K) (m : ℕ) {m' : ℕ} {hm1 : F.Def (m' + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} (X₀ : Lie N)
    (cB : ℝ) (S : EventSetting F m' hm1 c₁ χ₀ 10) : Prop where
  o_eq : S.o = 0
  RY_eq : S.RY = cubeRadius F m
  g_eq : ∀ V, S.g V = torusTreeGauge 0 S.RY V
  side_lt : 4 * S.RY < (F.side (m' + 1) : ℕ)
  prob_compl : F.law (m' + 1) hm1 S.𝒰ᶜ ≤ ENNReal.ofReal (Real.exp (-(cB * Real.log (F.βs m) ^ 4)))
  box_eq : ∀ V ∈ S.𝒰, boxField S.RY (S.Bfld V) =
    Real.sqrt (F.βs m' / F.βs (m' + 1)) • Bfield (F.βs (m' + 1)) c₁ X₀ S.RY V
  big : 2 * Real.log (F.βs m') ^ (2 * (10 : ℝ) + 7) < S.s⁻¹
  small : (8 * (S.RY : ℝ) + 1) * (2 * Real.log (F.βs m') ^ (2 * (10 : ℝ) + 7)) <
    c₁ * Real.sqrt (F.βs m')

/-- **Step 1** (12:146-151). -/
theorem exists_setting (hTa : Tail.Stmt N ε K) (hSi : Side.Stmt N ε K) (hTG : TreeGauge.Stmt N)
    {c₁ : ℝ} (hc : LogRadius N c₁) (χ₀ : ℝ → ℝ) :
    ∃ cB A₀ : ℝ, 0 < cB ∧ 10 ≤ A₀ ∧ ∀ X₀ : Lie N, ‖X₀‖ = 1 → ∀ (F : Flow K) (m m' : ℕ), A₀ ≤ F.βs m →
      m ≤ m' → ∀ hm1 : F.Def (m' + 1), F.βs m / 2 ≤ F.βs (m' + 1) →
      10 ≤ Real.log (F.βs m) ∧ ∃ S : EventSetting F m' hm1 c₁ χ₀ 10, IsGood F m X₀ cB S := by
  obtain ⟨ct, Ct, hct, hTail⟩ := hTa
  have hκ : 0 < kappa N := by
    have : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le two_pos K.two_le_N)
    unfold kappa; positivity
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1 (ev_setting Ct (Real.log K.c)
    (K.βstar + kappa N * Real.log K.b) hct hc.1 hκ)
  refine ⟨ct / 32, max 10 A₁, by positivity, le_max_left _ _, ?_⟩
  intro X₀ hX₀ F m m' hA hmm hm1 hhalf
  set x := F.βs m with hx
  have hα2 : F.βs (m' + 1) ≤ F.βs m' := YMFlow.Lib.OneStep.beta_succ_le F hm1
  have hα1 : F.βs m' ≤ x := YMFlow.Lib.OneStep.beta_le_of_le F hmm hm1.prev
  obtain ⟨-, hL10, hL3, hL4, hexp, hnum⟩ := hA₁ x ((le_max_right _ _).trans hA)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hnum _ _ hhalf hα2 hα1
  refine ⟨hL10, ?_⟩
  set α := F.βs m'
  set β' := F.βs (m' + 1)
  set R := ⌈Real.log x ^ 6⌉₊ with hR
  have hx0 : 10 ≤ x := (le_max_left _ _).trans hA
  have hβ1 : 1 ≤ β' := by linarith
  have hβ0 : 0 < β' := by linarith
  have hα0 : 0 < α := by linarith
  have hRpos : 1 ≤ R := Nat.one_le_ceil_iff.2 (by positivity)
  have hside : 4 * R < (F.side (m' + 1) : ℕ) := by
    obtain ⟨-, s1, s2⟩ := hSi F (m' + 1) hm1
    have h1 : (4 * (R : ℝ)) < ((F.side (m' + 1) : ℕ) : ℝ) := by
      refine lt_of_lt_of_le n7 (le_trans (le_of_eq ?_) (s2.trans s1))
      rw [sub_sub]
    exact_mod_cast h1
  haveI := isProbabilityMeasure_law F (m' + 1) hm1
  set t := β' ^ (-(1 / 2 : ℝ)) * Real.log β' ^ 2
  have hbf : ∀ V : Field (Torus (F.side (m' + 1))) (SU N), SmallPlaqT R t V →
      ∀ e, ‖Bfield β' c₁ X₀ R V e‖ ≤ Real.log x ^ 9 := fun V hV e =>
    bfield_small hTG hc hX₀ hβ1 (hα2.trans hα1) (by linarith) hL4 hside V hV e
  have hlaw := law_not_small F hm1 hct (hTail F (m' + 1) hm1) (by linarith : 0 < x) hhalf
    (hα2.trans hα1) (by linarith) (by linarith) hL3 n1
  have hmeas : MeasurableSet {V : Field (Torus (F.side (m' + 1))) (SU N) | SmallPlaqT R t V} :=
    measurableSet_smallPlaqT R t
  have hcompl : F.law (m' + 1) hm1 {V | SmallPlaqT R t V}ᶜ ≤
      ENNReal.ofReal (Real.exp (-(ct / 32 * Real.log x ^ 4))) := hlaw
  have hprob : Real.exp (-(Real.log α ^ (10 : ℝ))) ≤
      (F.law (m' + 1) hm1 {V | SmallPlaqT R t V}).toReal := by
    have h1 := prob_add_prob_compl (μ := F.law (m' + 1) hm1) hmeas
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    have h3 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hcompl
    linarith
  have hT := hTG.2.1
  have hevent := fun V (hV : V ∈ {V | SmallPlaqT R t V}) e he =>
    event_of hT hRpos hside hX₀ n4 V (hbf V hV) e he
  let S := mkS F m' hm1 c₁ χ₀ R {V | SmallPlaqT R t V} X₀ hX₀ hRpos n2 n3 (by omega) hmeas hprob
    fun V hV e he => ⟨(hevent V hV e he).1, (hevent V hV e he).2.trans n5⟩
  have hsinv : S.s⁻¹ = Real.sqrt α := sinv_eq_sqrt hα0
  refine ⟨S, rfl, rfl, fun V => rfl, hside, hcompl, fun V hV => ?_, ?_, n9⟩
  · have h1 := boxField_Bfld S hT rfl (fun V => rfl) hside hX₀ n4 V hV (hbf V hV)
    rw [h1, hsinv, Real.sqrt_div hα0.le, div_eq_inv_mul]
  · rw [hsinv]; exact n8

end YMFlow.M2.Proofs.BackstepM
