module

public import SigmaModel.Proofs.Range.BondDrift.TimeDerivative
public import SigmaModel.Proofs.Range.LatticeKernel.Kernel
public import SigmaModel.Proofs.Point.FreeHeat.HeatComparison
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Model.Heat.Semigroup

/-! # RelaxBondHeatCompare (P2:L6421–6425).
Duhamel's estimate in microscopic time and the generator norm for the translated bond.
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SigmaModel.BondDrift

open Bg Spectrum

noncomputable section

variable {n R : ℕ} [NeZero R]
local notation "State" => Config (Site R R) n
local notation "Array" => Site R R → ℝ

variable {β M N : ℝ}
local notation "π" => torusLaw β R R n
variable [IsProbabilityMeasure (torusLaw β R R n)]

private def budget (n : ℕ) (N : ℝ) : ℝ := (n : ℝ) - 1 + 2 * N ^ 2

private theorem budget_nonneg (hn : 1 ≤ n) : 0 ≤ budget n N := by
  unfold budget
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

private theorem residual_bound (hβ : 0 < β) (hn : 1 ≤ n)
    (H : ChordBudget π β M N) (f : Array)
    (hv : eLpNorm (relaxBondV (n := n) β f) 4 π ≤ ENNReal.ofReal M)
    (hmass : ∑ x, |f x| ≤ 2) :
    ‖(2 : ℝ) • errorClass π β f‖ ≤ 8 * M * budget n N / √β := by
  have hB : 0 ≤ budget n N := budget_nonneg hn
  have hj : eLpNorm (bondError (n := n) β f) 4 π ≤
      ENNReal.ofReal (2 * budget n N / √β) :=
    (bondError_bound hβ hn H f).trans (ENNReal.ofReal_le_ofReal (by
      change (∑ x, |f x|) * budget n N / √β ≤ _
      gcongr))
  have hvm : MemLp (relaxBondV (n := n) β f) 4 π :=
    (bondV_continuous β f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjm : MemLp (bondError (n := n) β f) 4 π :=
    (bondError_continuous β f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := centered_inner_bound hvm hjm H.nonnegM (by positivity) hv hj
    (errorClass π β f) (errorClass_ae π β f)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (2 * M * (2 * budget n N / √β)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

private theorem fixed_generator (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 1 ≤ β)
    (H : ChordBudget π β M N) :
    ∃ h : FunL2 π, IsGenerator (gradGraph π) (relaxBondW π β (relaxBondG R)) h ∧
      ‖h‖ ≤ (32 * M ^ 2 + 8 * M * budget n N) * β := by
  have hb : 0 < β := by linarith
  have hM := H.nonnegM
  let f := relaxBondG R
  have hv : eLpNorm (relaxBondV (n := n) β f) 4 π ≤ ENNReal.ofReal M :=
    translate_moment H (step R R 0)
  have hδ : eLpNorm (relaxBondV (n := n) β (arrayDelta f)) 4 π ≤ ENNReal.ofReal (8 * M) :=
    delta_translate_moment H (step R R 0)
  have hmass : ∑ x, |f x| ≤ 2 := abs_mass_translate (step R R 0)
  obtain ⟨h, hgen, hh⟩ := RelaxBondGenerator.proof n R hn hR β hb f
  change h =ᵐ[π] fun q => ((bondRaw β f q - ∫ η, bondRaw β f η ∂π : ℝ) : ℂ) at hh
  have hs := generator_split π β hb.ne' f h hh
  have hvm : MemLp (relaxBondV (n := n) β f) 4 π :=
    (bondV_continuous β f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdm : MemLp (relaxBondV (n := n) β (arrayDelta f)) 4 π :=
    (bondV_continuous β (arrayDelta f)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := centered_inner_bound hvm hdm H.nonnegM (by positivity) hv hδ
    (innerClass π β f (arrayDelta f)) (innerClass_ae π β f (arrayDelta f))
  have he := residual_bound hb (by omega) H f hv hmass
  have hB : 0 ≤ budget n N := budget_nonneg (by omega)
  have hK : 0 ≤ 8 * M * budget n N := by positivity
  have hsqrt : 1 ≤ √β := by simpa using Real.sqrt_le_sqrt hβ
  have h' : ‖β⁻¹ • h‖ ≤ 32 * M ^ 2 + 8 * M * budget n N := by
    rw [hs, smul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (2 * M * (8 * M)) + 8 * M * budget n N / √β :=
        add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num)) he
      _ ≤ _ := by
        have hd : 8 * M * budget n N / √β ≤ 8 * M * budget n N :=
          div_le_self hK hsqrt
        linarith
  refine ⟨h, hgen, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb.le)] at h'
  have h'' := mul_le_mul_of_nonneg_left h' hb.le
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, mul_comm β] at h''
  exact h''

private theorem heat_comparison (hk : RelaxBondLatticeKernel.Stmt)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (H : ChordBudget π β M N) (t : ℝ) (ht : 0 ≤ t) :
    ‖heat π (t / β) (relaxBondW π β (relaxBondF R)) -
      relaxBondW π β (relaxBondHeat t (relaxBondF R))‖ ≤
        (8 * M * budget n N) * t / √β := by
  have hM := H.nonnegM
  let f := relaxBondF R
  have hzero : relaxBondHeat 0 f = f := funext (hk R hR 0 le_rfl f).2.2.2.1
  by_cases ht0 : t = 0
  · simp [ht0, hzero, f, heat, graphHeat]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨P, hP, _, hPheat⟩ := ModelHeatCalculus.proof π hcl
  let u (s : ℝ) := relaxBondW π β (relaxBondHeat (max 0 (β * s)) f)
  have hu : Continuous u :=
    (W_heat_continuous π hk hR β f).comp_continuous
      (continuous_const.max (continuous_const.mul continuous_id))
      (fun s => show 0 ≤ max 0 (β * s) from le_max_left _ _)
  let K := 8 * M * budget n N / √β
  have hK : 0 ≤ K := by
    dsimp [K]
    have hB : 0 ≤ budget n N := budget_nonneg (by omega)
    positivity
  have hres (s : ℝ) (hs : s ∈ Set.Ioo 0 (t / β)) :
      ∃ a r : FunL2 π, IsGenerator (gradGraph π) (u s) a ∧
        HasDerivAt u (r - a) s ∧ ‖r‖ ≤ β * K := by
    have hs' : 0 < β * s := mul_pos hβ hs.1
    let g := relaxBondHeat (β * s) f
    obtain ⟨a, ha, haa⟩ := RelaxBondGenerator.proof n R hn hR β hβ g
    change a =ᵐ[π] fun q => ((bondRaw β g q - ∫ η, bondRaw β g η ∂π : ℝ) : ℂ) at haa
    have hsplit := generator_split π β hβ.ne' g a haa
    have ha' : a = β • ((2 : ℝ) •
        (innerClass π β g (arrayDelta g) + errorClass π β g)) := by
      rw [← hsplit, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    let r := β • ((2 : ℝ) • errorClass π β g)
    refine ⟨a, r, ?_, ?_, ?_⟩
    · simpa [u, max_eq_right hs'.le, g] using ha
    · have hder := (W_heat_deriv π hk hR β f hs').scomp s
        ((hasDerivAt_id s).const_mul β)
      have hd : HasDerivAt (fun y => relaxBondW π β (relaxBondHeat (β * y) f))
          (β • ((2 : ℝ) • -innerClass π β g (arrayDelta g))) s := by
        simpa [g, innerClass_neg, Function.comp_def] using hder
      have hder' : HasDerivAt u
          (β • ((2 : ℝ) • -innerClass π β g (arrayDelta g))) s := by
        apply hd.congr_of_eventuallyEq
        filter_upwards [eventually_gt_nhds hs.1] with y hy
        simp [u, max_eq_right (mul_nonneg hβ.le hy.le)]
      convert hder' using 1
      rw [ha', smul_add, smul_add]
      simp [r, smul_neg]
    · have hv := heatV_moment hk hR H (β * s) hs'.le
      have hm : ∑ x, |g x| ≤ 2 :=
        (hk R hR (β * s) hs'.le f).2.2.1.trans (by simpa [f] using abs_mass_translate (R := R) 0)
      have hb := residual_bound hβ (by omega) H g hv hm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left hb hβ.le
  have hest := FreeHeat.heat_residual_le P hP u hu (div_pos ht' hβ)
    (mul_nonneg hβ.le hK) hres
  rw [← hPheat] at hest
  have hu0 : u 0 = relaxBondW π β f := by simp [u, hzero]
  have hut : u (t / β) = relaxBondW π β (relaxBondHeat t f) := by
    simp [u, show β * (t / β) = t by field_simp, max_eq_right ht]
  rw [hu0, hut, norm_sub_rev] at hest
  refine hest.trans_eq ?_
  dsimp [K]
  field_simp

end

end SigmaModel.BondDrift

namespace SigmaModel

open BondDrift

theorem BondDrift.heat_compare_of_moments (hmom : RelaxBondMoments.Stmt) :
    RelaxBondHeatCompare.Stmt := by
  intro n hn a ha
  obtain ⟨M₀, hM₀, m4⟩ := hmom n hn a ha 4 (by norm_num)
  obtain ⟨N₀, hN₀, m8⟩ := hmom n hn a ha 8 (by norm_num)
  obtain ⟨b4, hb4, hm4⟩ := m4 1 le_rfl
  obtain ⟨b8, hb8, hm8⟩ := m8 1 le_rfl
  let M := M₀ * √(Real.log 3)
  let N := N₀ * √(Real.log 3)
  let C := 1 + 32 * M ^ 2 + 8 * M * budget n N
  have hM : 0 ≤ M := by positivity
  have hN : 0 ≤ N := by positivity
  have hB : 0 ≤ budget n N := budget_nonneg (by omega)
  have hK : 0 ≤ 8 * M * budget n N := by positivity
  refine ⟨C, max 1 (max b4 b8), by dsimp [C]; positivity,
    by positivity, ?_⟩
  intro β hβ R _ hR haR μ _
  have hb : 1 ≤ β := (le_max_left _ _).trans hβ
  have hb' : 0 < β := by linarith
  have hb₄ : b4 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hb₈ : b8 ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have H : ChordBudget μ β M N := by
    refine ⟨hM, hN, ?_, ?_⟩
    · intro x i
      simpa [M, μ, show (2 + 1 : ℝ) = 3 by norm_num] using hm4 β hb₄ R hR haR x i
    · intro x i
      simpa [N, μ, show (2 + 1 : ℝ) = 3 by norm_num] using hm8 β hb₈ R hR haR x i
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (heat_comparison RelaxBondLatticeKernel.proof hn hR hb' H t ht).trans
      (by dsimp [C]; gcongr; nlinarith [sq_nonneg M])
  · obtain ⟨h, hg, hh⟩ := fixed_generator hn hR hb H
    refine ⟨h, hg, hh.trans ?_⟩
    dsimp [C]
    gcongr
    linarith

end SigmaModel

