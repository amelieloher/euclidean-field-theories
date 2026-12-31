module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.PathPosed.Drift
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S9.PathPosed.Kernels
import Phi44Eps.Proofs.S9.PathPosed.Tangent

/-!
# Systems whose drift is a sum over lattices are well posed

`isWellPosed_of_sum` translates the results on the abstract integral equation (`Volterra.lean`, `Tangent.lean`) into `IsWellPosedBackward`, for a system whose drift has the form of `Drift.lean`; the factor `1/u` of the measure `du/u` is
put into the kernel. `isDriftData_of_exp` gives the conditions on the kernel from an exponential bound (`paper/phi44eps.tex`, line 3188).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace PathPosed

/-- The abstract statement: a system whose drift and response are sums over lattices is well posed. -/
theorem isWellPosed_of_sum {X I : Type} [Fintype I] (B : BackwardSystem X) {R₀ R : ℝ} (hR : R₀ ≤ R) {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ}
    {qb : X → I × Site → ℝ≥0∞} {G : I → Site → ℝ≥0∞} {m : I → ℝ → Field → Site → ℝ} {c : I → ℝ → Field → Site → Site → ℝ}
    (H : IsDriftData (fun x => 1 + ‖B.pos x‖) R₀ R ρ q qb G m c) (hd : ∀ u h x, B.drift u h x / u = sumDrift ρ κ q m u h x)
    (hresp : ∀ u h v x, B.response u h v x / u = sumResponse ρ κ q c u h v x) : IsWellPosedBackward B R₀ R := by
  classical
  intro M hM
  set w : X → ℝ := fun x => 1 + ‖B.pos x‖ with hw
  obtain ⟨K, hL⟩ := H.exists_isMajorant κ
  have hD := H.isLipschitz_drift κ
  -- the noise is a regular function
  have hMr : Regular w R₀ R M := by
    obtain ⟨f, hf, hc, A, hA⟩ := hM
    have h0 (r : ℝ) (z : Space) : coordDeriv (Fin.elim0 : Fin 0 → Fin 3) (f r) z = f r z := by simp [coordDeriv]
    refine ⟨⟨A, fun r hr x => ?_⟩, fun x => ?_⟩
    · have h := hA r hr 0 (by norm_num) Fin.elim0 (B.pos x)
      rwa [h0, ← (hf r hr).2 x] at h
    · have h := (hc 0 (by norm_num) Fin.elim0).comp (f := fun r => (r, B.pos x)) (s := Icc R₀ R) (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩
      refine h.congr fun r hr => ?_
      simp only [Function.comp_apply, h0]
      exact (hf r hr).2 x
  have hdata {h : X → ℝ} (hh : Grows w h) : Regular w R₀ R fun r x => h x + M r x := (Regular.const hh R₀ R).add hMr
  -- paths are the solutions of the abstract equation
  have hpath {h : X → ℝ} {U : ℝ → X → ℝ} : B.IsPath R₀ R M h U ↔
      Regular w R₀ R U ∧ ∀ r ∈ Icc R₀ R, ∀ x, U r x = (h x + M r x) + ∫ u in r..R, sumDrift ρ κ q m u (U u) x := by
    constructor
    · intro hU
      refine ⟨⟨hU.growth, hU.continuousOn⟩, fun r hr x => ?_⟩
      have h := hU.eq r hr x
      simp only [hd] at h
      rw [h]
      ring
    · rintro ⟨hU, eU⟩
      refine ⟨hU.growth, hU.continuousOn, fun r hr x => ?_⟩
      simp only [hd]
      rw [eU r hr x]
      ring
  have htan {q' : X → ℝ} {U V : ℝ → X → ℝ} : B.IsTangent R₀ R U q' V ↔
      Regular w R₀ R V ∧ ∀ r ∈ Icc R₀ R, ∀ x, V r x = q' x + ∫ u in r..R, sumResponse ρ κ q c u (U u) (V u) x := by
    constructor
    · intro hV
      refine ⟨⟨hV.growth, hV.continuousOn⟩, fun r hr x => ?_⟩
      have h := hV.eq r hr x
      simpa only [hresp] using h
    · rintro ⟨hV, eV⟩
      refine ⟨hV.growth, hV.continuousOn, fun r hr x => ?_⟩
      simp only [hresp]
      exact eV r hr x
  have hex (h : X → ℝ) (hh : B.IsLinear h) : ∃ U, B.IsPath R₀ R M h U :=
    (exists_solution hL hD hR (hdata hh)).imp fun U hU => hpath.2 hU
  let Φ : (X → ℝ) → ℝ → X → ℝ := fun h => if hh : B.IsLinear h then (hex h hh).choose else 0
  have hΦ {h : X → ℝ} (hh : B.IsLinear h) : B.IsPath R₀ R M h (Φ h) := by
    simp only [Φ, hh, dite_true]
    exact (hex h hh).choose_spec
  refine ⟨Φ, fun h hh => ⟨hΦ hh, fun U hU => ?_, fun q' hq' => ?_⟩⟩
  · exact eq_of_solutions hL hD (hpath.1 hU).1 (hpath.1 (hΦ hh)).1 (hpath.1 hU).2 (hpath.1 (hΦ hh)).2
  · have hadd (t : ℝ) : B.IsLinear (h + t • q') := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hq'
      refine ⟨a + |t| * b, fun x => ?_⟩
      rw [add_mul, mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add (ha x) ?_)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)
    have hUr := (hpath.1 (hΦ hh)).1
    have hD' := H.isLipschitz_response κ hUr
    obtain ⟨V, hV, eV⟩ := exists_solution hL hD' hR (Regular.const hq' R₀ R)
    refine ⟨V, htan.2 ⟨hV, eV⟩, fun V' hV' => eq_of_solutions hL hD' (htan.1 hV').1 hV (htan.1 hV').2 eV, ?_⟩
    have h0 : Φ (h + (0 : ℝ) • q') = Φ h := by rw [zero_smul, add_zero]
    refine hasDerivAt_solution hL hR hD (D' := sumResponse ρ κ q c) (fun u hu f v hf hv x => H.hasDerivAt_drift κ hu hf hv x) (m := fun r x => h x + M r x) hq'
      (U := fun t => Φ (h + t • q')) (V := V) (fun t => (hpath.1 (hΦ (hadd t))).1) (fun t r hr x => ?_) hV ?_ ?_
    · refine ((hpath.1 (hΦ (hadd t))).2 r hr x).trans ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [h0]
      exact hD'
    · simp only [h0]
      exact eV

/-- The conditions on the kernel follow from an exponential bound. -/
theorem isDriftData_of_exp {X I : Type} [Fintype I] {pos : X → Space} {a b : ℝ} {ρ : I × Site → X} {q : ℝ → X → I × Site → ℝ} {G : I → Site → ℝ≥0∞}
    {m : I → ℝ → Field → Site → ℝ} {c : I → ℝ → Field → Site → Site → ℝ} (hfam : ∀ i, IsMeanFamily a b (G i) (m i) (c i)) {C E : I → ℝ} (hE : ∀ i, 0 ≤ E i)
    (hρ : ∀ i y, ‖pos (ρ (i, y))‖ ≤ E i * siteNorm y) {C' : ℝ} (hC' : 0 ≤ C') {s : I → ℝ} (hs : ∀ i, 0 < s i) {η : I → X → Space} (hC : ∀ i, 0 ≤ C i)
    (hη : ∀ i x, ‖η i x‖ ≤ C i * ‖pos x‖) (hq : ∀ u ∈ Icc a b, ∀ x i z, |q u x (i, z)| ≤ C' * Real.exp (-(s i * ‖η i x - siteToSpace z‖)))
    (hm : ∀ x j, ContinuousOn (fun u => q u x j) (Icc a b)) :
    IsDriftData (fun x => 1 + ‖pos x‖) a b ρ q (fun x j => ENNReal.ofReal (C' * Real.exp (-(s j.1 * ‖η j.1 x - siteToSpace j.2‖)))) G m c := by
  choose T hT hT' using fun i => exists_tsum_exp_le (hs i)
  have hsum {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (i : I) : f i ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)
  refine ⟨hfam, fun x => by positivity, ⟨1 + ∑ i, E i, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hE i), fun i y => ?_⟩,
    fun u hu x j => ENNReal.ofReal_le_ofReal (hq u hu x j.1 j.2), ⟨1 + ∑ i, C' * (T i * (1 + C i)), ?_, fun x i => ?_⟩, fun x j => (hm x j).aestronglyMeasurable measurableSet_Icc⟩
  · have h1 : 0 ≤ siteNorm y := norm_nonneg _
    have h2 := mul_le_mul_of_nonneg_right (hsum hE i) h1
    have h3 : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ => hE i
    rw [siteWeight]
    linarith [hρ i y]
  · refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => ?_)
    have := hT i
    have := hC i
    positivity
  · have h0 (i : I) : 0 ≤ C' * (T i * (1 + C i)) := by
      have := hT i
      have := hC i
      positivity
    calc _ = ENNReal.ofReal C' * ∑' z, ENNReal.ofReal (Real.exp (-(s i * ‖η i x - siteToSpace z‖))) * ENNReal.ofReal (siteWeight z) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun z => by rw [ENNReal.ofReal_mul hC', mul_assoc]
      _ ≤ ENNReal.ofReal C' * ENNReal.ofReal (T i * (1 + ‖η i x‖)) := by
          gcongr
          exact hT' i _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hC']
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 + ‖η i x‖ ≤ (1 + C i) * (1 + ‖pos x‖) := by nlinarith [hη i x, hC i, norm_nonneg (pos x)]
          calc _ ≤ C' * (T i * ((1 + C i) * (1 + ‖pos x‖))) := by
                have := hT i
                gcongr
            _ = C' * (T i * (1 + C i)) * (1 + ‖pos x‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hsum h0 i]) (by positivity)

theorem continuousOn_flowKernel (ε : ℝ) {a b : ℝ} (ha : 0 < a) (x : Site) : ContinuousOn (fun u => flowKernel ε u x / u) (Icc a b) := by
  refine ContinuousOn.div ((continuousOn_const.mul (continuousOn_cutMass ε ha)).mul ?_) continuousOn_id fun u hu => (ha.trans_le hu.1).ne'
  exact ((Kernels.continuous_heatKernel x).comp (continuous_pow 2)).continuousOn

theorem continuousOn_cutDensity (ε : ℝ) {a b : ℝ} (ha : 0 < a) (y : Space) : ContinuousOn (fun u => cutDensity ε u y / 2 / u) (Icc a b) := by
  have h0 : ∀ u ∈ Icc a b, u ≠ 0 := fun u hu => (ha.trans_le hu.1).ne'
  refine ContinuousOn.div (ContinuousOn.div_const ((continuousOn_const.mul (continuousOn_cutMass ε ha)).mul ?_) _) continuousOn_id h0
  unfold spaceHeatKernel
  refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_) (ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu => ?_)))
  · have := h0 u hu
    positivity
  · have := h0 u hu
    positivity

end PathPosed

end Phi44Eps.Proofs
