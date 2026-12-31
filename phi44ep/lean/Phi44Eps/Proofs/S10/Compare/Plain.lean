module

public import Phi44Eps.Proofs.S10.Compare.Norms
public import Phi44Eps.Statements.S10.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.LateLaw.JetForms
public import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# Forms that do not depend on the source

Paper `paper/phi44eps.tex`, lines 3410–3420 and 3700–3706. The derivatives of `W_R` at zero source and the forms of measures on configurations do not depend on the source. The norm of such a form is at most that of a form with the same
values at zero source, and it bounds the values at unit tests. `exists_pair` compares the difference of two such forms with the difference of two measures.

The continuity of the derivatives of `log Z_R` in the position of the tests is copied from `S10/LateLaw/JetForms.lean`, where it is private.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open KernelNorm LatticeOps LateFixed

variable {l : ℕ} {ε R : ℝ}

/-- The form with the values `F q` at every source. -/
@[expose] def plain (F : (Fin l → Space → ℝ) → ℝ) : SourceForm l := fun _ q => F q

/-- `F` is continuous in the position of the tests. -/
@[expose] def Shifts (F : (Fin l → Space → ℝ) → ℝ) : Prop :=
  ∀ q : Fin l → Space → ℝ, (∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) → Continuous fun v : Fin l → Space => F fun i z => q i (z - v i)

/-- `F` for the tests `q_i ∘ O`. -/
@[expose] def turned (O : Space ≃ₗᵢ[ℝ] Space) (F : (Fin l → Space → ℝ) → ℝ) (q : Fin l → Space → ℝ) : ℝ := F fun i => q i ∘ O

theorem isC2Source_zero : IsC2Source 0 := ⟨contDiff_const, 0, fun k _ i z => by
  change |coordDeriv i (fun _ => 0) z| ≤ _
  simp [coordDeriv]⟩

private theorem amplitude_zero (a : Space) : c2Amplitude 0 a = 0 := by
  have h (p : (k : Fin 3) × (Fin k → Fin 3)) (z : Space) : coordDeriv p.2 0 z = 0 := by
    change coordDeriv p.2 (fun _ => 0) z = 0
    simp [coordDeriv]
  simp [c2Amplitude, h]

/-! ### Continuity and measurability -/

theorem Shifts.sub {F G : (Fin l → Space → ℝ) → ℝ} (hF : Shifts F) (hG : Shifts G) : Shifts fun q => F q - G q := fun q hq => (hF q hq).sub (hG q hq)

theorem Shifts.turned {F : (Fin l → Space → ℝ) → ℝ} (hF : Shifts F) (O : Space ≃ₗᵢ[ℝ] Space) : Shifts (turned O F) := fun q hq => by
  have h := hF (fun i => q i ∘ O) fun i => ⟨(hq i).1.comp O.contDiff, (hq i).2.comp_homeomorph O.toHomeomorph⟩
  refine (h.comp (f := fun (v : Fin l → Space) i => O.symm (v i)) (continuous_pi fun i => O.symm.continuous.comp (continuous_apply i))).congr fun v => ?_
  refine congrArg F (funext fun i => funext fun z => ?_)
  simp only [Function.comp_apply, map_sub, LinearIsometryEquiv.apply_symm_apply]

theorem Shifts.measurable {F : (Fin l → Space → ℝ) → ℝ} (hF : Shifts F) : Measurable (formSup (plain F)) :=
  LowerSemicontinuous.measurable (formSupMeasurable l _ fun _ _ q hq => hF q hq)

/-- (The proof is that of `KernelNorm.measurable_testSup`.) -/
theorem shifts_config (hl : 1 ≤ l) (μ : SignedMeasure (Fin l → Space)) : Shifts (configForm μ) := fun q hq => by
  have := isFiniteMeasure_variation μ
  let j : Fin l := ⟨0, hl⟩
  have hb (i : Fin l) : ∃ C, ∀ z, ‖q i z‖ ≤ C := (hq i).2.exists_bound_of_continuous (hq i).1.continuous
  choose C hC using hb
  have hC0 (i : Fin l) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  have ht : IsTuple q j (1 + ∑ i, C i) := ⟨fun i => (hq i).1.continuous, le_add_of_nonneg_right (sum_nonneg fun i _ => hC0 i),
    fun i z => (hC i z).trans ((single_le_sum (fun i _ => hC0 i) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)),
    (hq j).1.continuous.integrable_of_hasCompactSupport (hq j).2⟩
  have he (v : Fin l → Space) : configForm μ (fun i z => q i (z - v i)) = ∫ᵛ z, tupleInt q (z - v) ∂•μ := by
    simp only [configForm, tupleInt, Pi.sub_apply, add_sub_assoc]
  simp only [he]
  refine VectorMeasure.continuous_of_dominated (bound := fun _ => (1 + ∑ i, C i) ^ l * ∫ a, |q j a|) (fun v => ?_)
    (fun v => Eventually.of_forall fun z => ht.abs_tupleInt_le _) (integrable_const _) (Eventually.of_forall fun z => ?_)
  · exact (ht.continuous_tupleInt.comp (by fun_prop)).aestronglyMeasurable
  · exact ht.continuous_tupleInt.comp (by fun_prop)

/-! ### The derivatives of `log Z_R` -/

private theorem isSource_unitSource (hR : 1 ≤ R) {h : Space → ℝ} (hh : IsC2Source h) : IsSource (unitSource ε R h) := by
  have hR0 : 0 < R := by linarith
  have hν : 0 < R ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨-, a, ha⟩ := hh
  have h0 (z : Space) : |h z| ≤ a * (1 + ‖z‖) := by simpa only [coordDeriv, iteratedFDeriv_zero_apply] using ha 0 (by norm_num) Fin.elim0 z
  have ha0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (h0 0)
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * a, fun z => ?_⟩
  rw [unitSource, abs_mul, abs_of_pos hν, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ((h0 _).trans (mul_le_mul_of_nonneg_left ?_ ha0)) hν.le
  have h1 : ‖scaledSite R z‖ ≤ siteNorm z := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  linarith

private theorem finite_near (hR : 0 < R) (B : ℝ) : {x : Site | ‖scaledSite R x‖ ≤ B}.Finite := by
  let L : ℤ := ⌈R * B⌉
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-L) L)).subset fun x hx k => ?_
  have hc := (PiLp.norm_apply_le (scaledSite R x) k).trans hx
  change ‖R⁻¹ * (x k : ℝ)‖ ≤ B at hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)] at hc
  have h : |(x k : ℝ)| ≤ R * B := by rwa [inv_mul_le_iff₀ hR] at hc
  have h' := abs_le.mp (h.trans (Int.le_ceil (R * B)))
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

/-! ### Expansion in the values of the tests -/

/-- The function on the lattice with given values on a finite set. -/
private noncomputable def extend (S : Finset Site) (f : S → ℝ) : Field := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0

private theorem extend_support (S : Finset Site) (f : S → ℝ) : (extend S f).support.Finite := S.finite_toSet.subset fun x hx => by
  by_contra h
  exact hx (dite_eq_right h)

/-- The derivative of order `l` as a multilinear map of the values on a finite set. -/
private noncomputable def jetMap {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Field} (hh : IsSource h) (S : Finset Site) : MultilinearMap ℝ (fun _ : Fin l => S → ℝ) ℝ where
  toFun f := T l h fun i => extend S (f i)
  map_update_add' {dec} f i u v := by
    have hu (w : S → ℝ) : (fun j => extend S (Function.update f i w j)) = Function.update (fun j => extend S (f j)) i (extend S w) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have h1 := hT.linear l hl h hh (fun j => extend S (f j)) (fun j => extend_support S _) i (extend S u) (extend S v) 1 1 (extend_support S u) (extend_support S v)
    have h2 : extend S (u + v) = (1 : ℝ) • extend S u + (1 : ℝ) • extend S v := by
      funext x
      by_cases hx : x ∈ S <;> simp [extend, hx]
    obtain rfl : dec = instDecidableEqFin l := Subsingleton.elim _ _
    rw [hu, hu, hu, h2, h1, one_mul, one_mul]
  map_update_smul' {dec} f i c u := by
    have hu (w : S → ℝ) : (fun j => extend S (Function.update f i w j)) = Function.update (fun j => extend S (f j)) i (extend S w) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have h1 := hT.linear l hl h hh (fun j => extend S (f j)) (fun j => extend_support S _) i (extend S u) (extend S u) c 0 (extend_support S u) (extend_support S u)
    have h2 : extend S (c • u) = c • extend S u + (0 : ℝ) • extend S u := by
      funext x
      by_cases hx : x ∈ S <;> simp [extend, hx]
    obtain rfl : dec = instDecidableEqFin l := Subsingleton.elim _ _
    rw [hu, hu, h2, h1, zero_mul, add_zero, smul_eq_mul]

private theorem jetMap_continuous {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Field} (hh : IsSource h) (S : Finset Site) : Continuous (jetMap hT hl hh S) := by
  have he (f : Fin l → S → ℝ) : jetMap hT hl hh S f = ∑ r : Fin l → S, (∏ i, f i (r i)) * jetMap hT hl hh S fun i => Pi.single (r i) 1 := by
    have h1 : f = fun i => ∑ j : S, f i j • (Pi.single j 1 : S → ℝ) := by
      funext i
      exact pi_eq_sum_univ' (f i)
    conv_lhs => rw [h1]
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [show ⇑(jetMap hT hl hh S) = _ from funext he]
  fun_prop

/-- The values of a test on the lattice. -/
private theorem jetForm_eq {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {h : Space → ℝ} (hh : IsSource (unitSource ε R h)) (S : Finset Site) {q : Fin l → Space → ℝ}
    (hq : ∀ i, ∀ x : Site, x ∉ S → q i (scaledSite R x) = 0) : jetForm ε R T l h q = jetMap hT hl hh S fun i x => unitSource ε R (q i) x.1 := by
  change T l (unitSource ε R h) (fun i => unitSource ε R (q i)) = T l (unitSource ε R h) fun i => extend S fun x => unitSource ε R (q i) x.1
  congr 1
  funext i x
  by_cases hx : x ∈ S
  · rw [extend, dite_eq_left hx]
  · rw [extend, dite_eq_right hx, unitSource, hq i x hx, mul_zero]

private theorem exists_sites (hR : 0 < R) {q : Fin l → Space → ℝ} (hq : ∀ i, HasCompactSupport (q i)) (A : ℝ) :
    ∃ S : Finset Site, ∀ v : Fin l → Space, ‖v‖ ≤ A → ∀ i, ∀ x : Site, x ∉ S → q i (scaledSite R x - v i) = 0 := by
  have hb (i : Fin l) : ∃ B, ∀ z ∈ tsupport (q i), ‖z‖ ≤ B := (hq i).isCompact.isBounded.exists_norm_le
  choose B hB using hb
  have hf := finite_near hR ((∑ i, |B i|) + A)
  refine ⟨hf.toFinset, fun v hv i x hx => ?_⟩
  by_contra h
  refine hx (hf.mem_toFinset.2 ?_)
  have h1 := hB i _ (subset_tsupport _ h)
  have h2 : B i ≤ ∑ i, |B i| := (le_abs_self _).trans (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have h3 := (norm_le_pi_norm v i).trans hv
  have h4 : ‖scaledSite R x‖ ≤ ‖scaledSite R x - v i‖ + ‖v i‖ := by simpa using norm_add_le (scaledSite R x - v i) (v i)
  exact h4.trans (add_le_add (h1.trans h2) h3)

theorem shifts_jet {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) (hR : 1 ≤ R) : Shifts (jetForm ε R T l 0) := fun q hq => by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hs := isSource_unitSource (ε := ε) hR isC2Source_zero
  rw [continuous_iff_continuousAt]
  intro v₀
  obtain ⟨S, hS⟩ := exists_sites hR0 (fun i => (hq i).2) (‖v₀‖ + 1)
  have hc : Continuous fun v : Fin l → Space => jetMap hT hl hs S fun i x => unitSource ε R (fun z => q i (z - v i)) x.1 := by
    refine (jetMap_continuous hT hl hs S).comp (continuous_pi fun i => continuous_pi fun x => ?_)
    exact continuous_const.mul ((hq i).1.continuous.comp (continuous_const.sub (continuous_apply i)))
  refine hc.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
  refine (jetForm_eq hT hl hs S (hS v ?_)).symm
  have h1 : ‖v - v₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
  linarith

/-! ### Linearity -/

theorem multilinear_jet {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) (hR : 1 ≤ R) : IsMultilinearForm (plain (jetForm ε R T l 0)) :=
  fun _ _ => Transfer.isMultilinear_jetForm hR (fun h hh => hT.linear l hl h hh) 0 isC2Source_zero

theorem multilinear_turned {F : (Fin l → Space → ℝ) → ℝ} (hF : IsMultilinearForm (plain F)) (O : Space ≃ₗᵢ[ℝ] Space) : IsMultilinearForm (plain (turned O F)) := by
  intro h hh q hq i u v a b hu hu' hv hv'
  have hw (w : Space → ℝ) : (fun j => Function.update q i w j ∘ O) = Function.update (fun j => q j ∘ O) i (w ∘ O) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hc {w : Space → ℝ} (hw : HasCompactSupport w) : HasCompactSupport (w ∘ O) := hw.comp_homeomorph O.toHomeomorph
  simp only [plain, turned, hw]
  exact hF h hh _ (fun j => ⟨(hq j).1.comp O.contDiff, hc (hq j).2⟩) i (u ∘ O) (v ∘ O) a b (hu.comp O.contDiff) (hc hu') (hv.comp O.contDiff) (hc hv')

theorem multilinear_sub {F G : (Fin l → Space → ℝ) → ℝ} (hF : IsMultilinearForm (plain F)) (hG : IsMultilinearForm (plain G)) : IsMultilinearForm (plain fun q => F q - G q) := by
  intro h hh q hq i u v a b hu hu' hv hv'
  have h1 := hF h hh q hq i u v a b hu hu' hv hv'
  have h2 := hG h hh q hq i u v a b hu hu' hv hv'
  simp only [plain] at h1 h2 ⊢
  rw [h1, h2]
  ring

private theorem homogeneous_config (μ : SignedMeasure (Fin l → Space)) (q : Fin l → Space → ℝ) (c : ℝ) : configForm μ (fun i z => c * q i z) = c ^ l * configForm μ q := by
  have h : tupleInt (fun i z => c * q i z) = fun z => c ^ l * tupleInt q z := by
    funext z
    simp only [tupleInt, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, integral_const_mul]
  rw [configForm_eq, configForm_eq, h]
  exact VectorMeasure.integral_fun_smul _ _ (c ^ l) (tupleInt q)

/-! ### Values -/

theorem formNorm_plain_le (T : SourceForm l) : formNorm (plain (T 0)) ≤ formNorm T := by
  refine lintegral_mono fun a => mul_le_mul' le_rfl ?_
  refine iSup_le fun x => iSup₂_le fun h hh => iSup₂_le fun q hq => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup_of_le x (le_iSup₂_of_le 0 isC2Source_zero (le_iSup₂_of_le q hq le_rfl)))
  simp only [amplitude_zero, Real.iSup_const_zero, add_zero, one_pow, div_one]
  refine div_le_self (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right ?_))
  exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity

theorem exists_zero_le (l : ℕ) (hl : 1 ≤ l) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ T : SourceForm l, IsMultilinearForm (plain (T 0)) → formNormZero T ≤ D * formNorm (plain (T 0)) := by
  obtain ⟨C, hC, h⟩ := formPointBound l hl
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun T hT => iSup_le fun a => iSup₂_le fun q hq => ?_⟩
  refine (h _ hT 0 a q isC2Source_zero hq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  simp only [amplitude_zero, Real.iSup_const_zero, add_zero, one_pow, mul_one]
  exact div_le_self hC.le (one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg))

private theorem formNorm_flip (F G : (Fin l → Space → ℝ) → ℝ) : formNorm (plain fun q => F q - G q) = formNorm (plain fun q => G q - F q) := by
  simp only [formNorm, formSup, plain, abs_sub_comm]

/-! ### Two forms and two measures -/

private theorem config_pair (hl : 1 ≤ l) (O : Space ≃ₗᵢ[ℝ] Space) (μ ν : SignedMeasure (Fin l → Space)) :
    configNorm (μ - ν.map (rotateConfig O)) = formNorm (plain fun q => configForm μ q - turned O (configForm ν) q) := by
  refine formNorm_congr fun g a q hq => ?_
  have ht := isTuple_unitTest hq ⟨0, hl⟩
  have hc := ht.continuous_tupleInt.measurable
  have hb := ht.abs_tupleInt_le
  have e (z : Fin l → Space) : tupleInt q (rotateConfig O z) = tupleInt (fun i => q i ∘ O) z := by
    rw [tupleInt, tupleInt, ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
    simp only [rotateConfig, Function.comp_apply, map_add]
  change configForm (μ - ν.map (rotateConfig O)) q = configForm μ q - configForm ν fun i => q i ∘ O
  rw [configForm_eq, configForm_eq, configForm_eq, integral_sub_bdd _ _ hc hb, integral_map_bdd _ (measurable_rotateConfig O) hc hb]
  simp only [e]

/-- **Two forms and two measures.** If `J` is near the form of `μ` and `J'` near that of `ν`, then `J - J'(· ∘ O)` is near the form of `μ - Oν`. -/
theorem form_pair (hl : 1 ≤ l) (O : Space ≃ₗᵢ[ℝ] Space) {J J' : (Fin l → Space → ℝ) → ℝ} (hJ : Shifts J) (hJ' : Shifts J') (hh : IsHomogeneousForm (plain J')) (μ ν : SignedMeasure (Fin l → Space)) :
    formNorm (plain fun q => J q - turned O J' q) ≤ configNorm (μ - ν.map (rotateConfig O)) +
        (formNorm (plain fun q => J q - configForm μ q) + turn l * formNorm (plain fun q => J' q - configForm ν q)) ∧
      configNorm (μ - ν.map (rotateConfig O)) ≤ formNorm (plain fun q => J q - turned O J' q) +
        (formNorm (plain fun q => J q - configForm μ q) + turn l * formNorm (plain fun q => J' q - configForm ν q)) := by
  have cμ := shifts_config hl μ
  have cν := shifts_config hl ν
  have h1 : formNorm (plain (turned O fun q => J' q - configForm ν q)) ≤ turn l * formNorm (plain fun q => J' q - configForm ν q) := by
    refine formNorm_rotate O (T := plain fun q => J' q - configForm ν q) fun h hh' q hq c => ?_
    have h2 := hh h hh' q hq c
    simp only [plain] at h2 ⊢
    rw [h2, homogeneous_config, mul_sub]
  have h2 : formNorm (plain fun q => (J q - configForm μ q) - turned O (fun q => J' q - configForm ν q) q) ≤
      formNorm (plain fun q => J q - configForm μ q) + turn l * formNorm (plain fun q => J' q - configForm ν q) :=
    (formNorm_sub_le (T := plain fun q => J q - configForm μ q) (plain (turned O fun q => J' q - configForm ν q)) (hJ.sub cμ).measurable).trans (add_le_add le_rfl h1)
  rw [config_pair hl]
  constructor
  · have e : (plain fun q => J q - turned O J' q) = (plain fun q => configForm μ q - turned O (configForm ν) q) -
        plain fun q => turned O (fun q => J' q - configForm ν q) q - (J q - configForm μ q) := by
      funext h q
      simp only [plain, turned, Pi.sub_apply]
      ring
    rw [e]
    refine (formNorm_sub_le _ (cμ.sub (cν.turned O)).measurable).trans (add_le_add le_rfl ?_)
    rwa [formNorm_flip]
  · have e : (plain fun q => configForm μ q - turned O (configForm ν) q) = (plain fun q => J q - turned O J' q) -
        plain fun q => (J q - configForm μ q) - turned O (fun q => J' q - configForm ν q) q := by
      funext h q
      simp only [plain, turned, Pi.sub_apply]
      ring
    rw [e]
    exact (formNorm_sub_le _ (hJ.sub (hJ'.turned O)).measurable).trans (add_le_add le_rfl h2)

end Phi44Eps.Proofs.Compare
