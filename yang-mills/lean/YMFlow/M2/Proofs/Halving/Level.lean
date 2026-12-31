module

public import YMFlow.M2.Proofs.Halving.Poly
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Torus.Torus08

/-!
# x.halving: one pair at the level `m' = m - j` (case `j ≤ m`)

The realization of l.covariance (indexed by `Fin j`) gives the independent fields `Z_{m'}, …, Z_{m-1}`;
`pair_bound` with (e.telescope), (e.growth), (e.reset), l.gauge, l.localisation (`Bound`, `Far`) at the
level `m'` and l.lift for `J_{m',j}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The fields `Z_{m'+i}`, `i < j`, indexed by `ℕ`. -/
@[expose] def natFam {Ω₀ : Type} {j : ℕ} (Z : Fin j → Ω₀ → Field ℤ (Lie N)) (i : ℕ) (ω : Ω₀) :
    Field ℤ (Lie N) := if h : i < j then Z ⟨i, h⟩ ω else 0

theorem levelFamily_of {p : BlockParams} {m j : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : Fin j → Ω₀ → Field ℤ (Lie N)} (h : Covariance.Realization p m j P Z) :
    IsLevelFamily p m j P (natFam Z) := by
  have e : (fun i : Fin j => natFam Z (i : ℕ)) = Z := funext fun i => by
    funext ω; simp [natFam]
  refine ⟨h.1, ?_⟩
  rw [e]; exact h.2

theorem norm_cut_le {β M : ℝ} {A : Field ℤ (Lie N)} {e : Link ℤ} (hM : ∀ f, ‖A f‖ ≤ M) (f : Link ℤ) :
    ‖cutField β A e f‖ ≤ M := by
  unfold cutField
  by_cases h : f ∈ nearLinks β e
  · rw [Set.indicator_of_mem h]; exact hM f
  · rw [Set.indicator_of_notMem h, norm_zero]; exact (norm_nonneg _).trans (hM f)

theorem cut_zero {β : ℝ} {A : Field ℤ (Lie N)} {e f : Link ℤ} (h : f ∉ nearLinks β e) :
    cutField β A e f = 0 := by
  unfold cutField; rw [Set.indicator_of_notMem h]

theorem cut_eq {β : ℝ} {A : Field ℤ (Lie N)} {e f : Link ℤ} (h : f ∈ nearLinks β e) :
    A f = cutField β A e f := by
  unfold cutField; rw [Set.indicator_of_mem h]

/-- `4(C^j + 2Cℓ^{-1}) ≤ (log β')^{D'}` for `log β ≥ 12 max(C,1)`. -/
theorem gg_le {β β' C D' : ℝ} (hβ : 3 ≤ β) {j : ℕ} (hj : IsHalvingDepth K.b β j) (hC : 0 < C)
    (hL : 12 * max C 1 ≤ Real.log β) (hD' : aCof K C + 1 ≤ D') (hLL : Real.log β ≤ Real.log β') :
    4 * ggOf C K.b j ≤ Real.log β' ^ D' := by
  have hL1 := Lib.Gaussian.one_le_log hβ
  have hb : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  have haC : 0 ≤ aCof K C := by
    unfold aCof
    have : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right _ _)
    have : 0 < Real.log K.b := Real.log_pos (by linarith)
    positivity
  have hG := pow_le_aC hβ hj hC
  have hinv : ((K.b : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hα : C * ((K.b : ℝ)⁻¹) ^ j ≤ max C 1 := (mul_le_of_le_one_right hC.le hinv).trans (le_max_left _ _)
  have hLa : 1 ≤ Real.log β ^ aCof K C := Real.one_le_rpow hL1 haC
  have hCC : 1 ≤ max C 1 := le_max_right _ _
  have h1 : 4 * ggOf C K.b j ≤ 12 * max C 1 * Real.log β ^ aCof K C := by
    unfold ggOf alphaOf; nlinarith
  have h2 : 12 * max C 1 * Real.log β ^ aCof K C ≤ Real.log β ^ (aCof K C + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (Real.log β ^ aCof K C)]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : Real.log β ^ (aCof K C + 1) ≤ Real.log β ^ D' := Real.rpow_le_rpow_of_exponent_le hL1 hD'
  have h4 : Real.log β ^ D' ≤ Real.log β' ^ D' :=
    Real.rpow_le_rpow (by linarith) hLL (by linarith)
  linarith

section Pair

variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} {D ε₁ : ℝ}

/-- **One pair and one basis triple at the level `m - j`** (`j ≤ m`, `log β_m ≥ 12 max(C,1)`). -/
theorem pair_level (S : Setup K u cdec Cdec C2 C3 D ε₁) (Dt : ContractionData K u cdec Cdec C2 C3)
    {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ} (hj : IsHalvingDepth K.b (Dt.βs m) j) (hjm : j ≤ m)
    (hL : 12 * max S.C 1 ≤ Real.log (Dt.βs m))
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) (e₁ : Link ℤ)
    (q : Link ℤ × Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖(Dt.R m).deriv (cutField (Dt.βs m) A e₁) ![e₁, q.1, q.2] (Lib.Gaussian.bas as)‖ₑ ≤
      detE0 (Dt.βs (m - j)) S.c S.C K.b j q.1 ((K.b : ℝ) ^ j * Real.log (Dt.βs m) ^ 4)
          (ENNReal.ofReal (S.CB * Dt.βs (m - j) ^ S.CB))
          (ENNReal.ofReal (S.CF * Dt.βs (m - j) ^ (-(u + 1))))
          (ENNReal.ofReal (S.Cg * Dt.βs (m - j) ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁))) +
        ∑ _f ∈ bigY (Dt.βs (m - j)) K.b j q.1 ((K.b : ℝ) ^ j * Real.log (Dt.βs m) ^ 4),
          detC1 (Dt.βs (m - j)) S.C K.b j *
            (starNorm (Dt.R (m - j)) D + ENNReal.ofReal (S.CR * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁))) +
        ENNReal.ofReal (colOf S.c S.C K.b j) * ENNReal.ofReal (S.C ^ j) * ENNReal.ofReal (S.C ^ j) *
          ENNReal.ofReal (S.CB * Dt.βs (m - j) ^ S.CB) *
          ((bigY (Dt.βs (m - j)) K.b j q.1 ((K.b : ℝ) ^ j * Real.log (Dt.βs m) ^ 4)).card *
            ENNReal.ofReal (S.CG * Dt.βs m ^ (-(S.CB + u + 1)))) +
        ENNReal.ofReal (S.CT * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁)) := by
  have hβ := Dt.hyp.three_le m hm
  have hm' : m - j ≤ Dt.M := by omega
  obtain ⟨hβ1, -, -⟩ := level_down Dt hm hj hjm
  have hLL' : Real.log (Dt.βs m) ≤ Real.log (Dt.βs (m - j)) := Real.log_le_log (by linarith) hβ1
  obtain ⟨Ω, hΩ, P, Z, hZ⟩ := S.cov (m - j) j
  haveI : IsProbabilityMeasure P := hZ.1
  have hZ' := levelFamily_of hZ
  have hn : m - (m - j) = j := by omega
  have hB : ∀ f, ‖cutField (Dt.βs m) A e₁ f‖ ≤ Real.log (Dt.βs m) ^ D := norm_cut_le hA
  have hB0 : ∀ f, f ∉ nearLinks (Dt.βs m) e₁ → cutField (Dt.βs m) A e₁ f = 0 :=
    fun f hf => cut_zero hf
  have hZn : IsLevelFamily K.params (m - j) (m - (m - j)) P (natFam Z) := by rw [hn]; exact hZ'
  have htel := S.tele Dt m hm j hj (m - j) rfl _ hB ![e₁, q.1, q.2] (Lib.Gaussian.bas as) (bas_norm as) Ω P
    (natFam Z) hZn
  rw [hn] at htel
  have hres := fun f => S.reset Dt m hm j hj hjm e₁ _ hB hB0 Ω P (natFam Z) hZ' f
  have hb : 0 < K.params.b := by show 0 < K.b; have := K.three_le_b; omega
  have hGg0 : 0 ≤ ggOf S.C K.b j := by unfold ggOf alphaOf; have := S.C_pos; positivity
  have h4 := gg_le hβ hj S.C_pos hL S.aC_le hLL'
  have key := pair_bound (Dt.R (m - j))
    (fun ω => telescopeField K.params (m - j) j (cutField (Dt.βs m) A e₁) (natFam Z) 0 ω)
    (S.lift j (m - j)) S.c_pos S.C_pos hb ![e₁, q.1, q.2] as
    (ρ := (K.b : ℝ) ^ j * Real.log (Dt.βs m) ^ 4)
    (fun ω f0 => (rowTau_le _ _ f0 zero_le_one).trans
      (S.bound Dt (m - j) hm' 2 (by norm_num) _ f0).2)
    ENNReal.ofReal_ne_top
    (fun ω f0 => (rowFar_le _ _ f0).trans (S.far Dt (m - j) hm' 2 (by norm_num) _ f0))
    (fun f => {ω | ENNReal.ofReal (Real.log (Dt.βs (m - j)) ^ S.D') <
      weightedSup (telescopeField K.params (m - j) j (cutField (Dt.βs m) A e₁) (natFam Z) 0 ω) f S.D'})
    (fun ω f _ hω => gauge_scalar (Dt.R (m - j)) S.one_le_D' hGg0 h4
      (fun φ hφ A₂ hA₂ X₁ hX₁ => S.gauge Dt (m - j) hm' f φ hφ _ A₂ (not_lt.1 hω) hA₂ X₁ hX₁))
    (fun f _ => by
      have := S.growth Dt m hm j hj (m - j) rfl _ hB Ω P (natFam Z) hZn 0 (Nat.zero_le _) f
      rw [hn, add_zero] at this
      exact this)
    (fun f _ => (hres f).1) htel
  refine key.trans (add_le_add (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun f _ => ?_)) le_rfl) le_rfl)
  exact mul_le_mul_right (hres f).2 _

end Pair

end YMFlow.M2.Proofs.Halving
