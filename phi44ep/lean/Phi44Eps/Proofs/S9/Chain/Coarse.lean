module

public import Phi44Eps.Statements.S9.ChainStatements
public import Phi44Eps.Proofs.S9.Chain.Noise
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus

/-!
# The coarse observations: Lemma 9.7(ii)

Paper `paper/phi44eps.tex`, lines 2966–2970 and 2981–2984. The target is `observationChainCoarse`. In a chain the noise of the coarse observations given `h_r` is
`ζ_u - D_{u,R} D_{r,R}⁻¹ ζ_r`, because the terms with `φ` cancel (`coarseNoise_eq`), and its covariance with `ζ_s`, `s ≤ r`, vanishes. In the same way
`h_s - h_r - D_{s,r} φ = ζ_s - ζ_r` for `s ≤ r` (`fineNoise_eq`), and its covariance with `ζ_u`, `u ≥ r`, vanishes. This is the part of Lemma 9.7(i) on the finer observations
(line 2992): `fineNoise`, `indepFun_fine`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace Chain

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
  {H : ℝ → Ω → TorusField N} {r : ℝ}

/-- The noise `ζ_r = h_r - h - D_{r,R} φ` of a chain. -/
@[expose] noncomputable def chainNoise (N : ℕ) [NeZero N] (ε : ℝ) (R : ℝ≥0∞) (h : TorusField N) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N) : ℝ → Ω → TorusField N :=
  obsNoise (fun r => torusWindowMatrix N ε r R) (fun _ => h) φ H

omit [MeasurableSpace Ω] in
theorem chainNoise_eq (u : ℝ) (ω : Ω) : chainNoise N ε R h φ H u ω = H u ω - h - torusWindowMatrix N ε u R *ᵥ φ ω := by
  funext x
  simp only [chainNoise, obsNoise, tsum_fintype, Pi.sub_apply, Matrix.mulVec, dotProduct]

omit [MeasurableSpace Ω] in
theorem obs_eq_chainNoise (u : ℝ) (ω : Ω) : H u ω = h + torusWindowMatrix N ε u R *ᵥ φ ω + chainNoise N ε R h φ H u ω := by
  rw [chainNoise_eq]
  abel

theorem measurable_mulVec (S : Matrix (TorusSite N) (TorusSite N) ℝ) : Measurable fun ψ : TorusField N => S *ᵥ ψ :=
  (by fun_prop : Continuous fun ψ : TorusField N => S *ᵥ ψ).measurable

theorem measurable_chainNoise (hch : IsTorusChain N ε g lam R h φ H P) {u : ℝ} (hu : u ∈ chainLengths R) : Measurable (chainNoise N ε R h φ H u) := by
  rw [funext (chainNoise_eq u)]
  exact ((hch.measurable_obs u hu).sub_const h).sub ((measurable_mulVec _).comp hch.measurable_field)

omit [MeasurableSpace Ω] in
theorem reduced_eq {X : Type} [Fintype X] (A : Matrix X X ℝ) (ζ : ℝ → Ω → X → ℝ) (u : ℝ) (ω : Ω) : reduced A r ζ u ω = ζ u ω - A *ᵥ ζ r ω := rfl

/-! ### The matrices -/

theorem mem_chainLengths_of_lt (hr : 0 < r) (hrR : ENNReal.ofReal r < R) : r ∈ chainLengths R := ⟨hr, hrR.le⟩

theorem coarse_subset (hr : 0 < r) : coarseLengths r R ⊆ chainLengths R := fun _ hu => ⟨hr.trans_le hu.1, hu.2⟩

theorem fine_subset (hr : r ∈ chainLengths R) : Ioc 0 r ⊆ chainLengths R := fun _ hu => ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans hr.2⟩

theorem chainLengths_ofReal (hr : 0 < r) : chainLengths (ENNReal.ofReal r) = Ioc 0 r := ext fun _ => mem_chainLengths_ofReal hr

/-- `D_{s,R} = D_{s,r} + D_{r,R}`. -/
theorem window_add (ε s : ℝ) (hr : 0 < r) (R : ℝ≥0∞) : torusWindowMatrix N ε s R = torusWindowMatrix N ε s (ENNReal.ofReal r) + torusWindowMatrix N ε r R := by
  ext x y
  rw [Matrix.add_apply, torusWindowMatrix, torusWindowMatrix, torusWindowMatrix, torusWindowKernel_ofReal N ε s hr, torusWindowKernel, torusWindowKernel]
  ring

theorem window_transpose (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {u : ℝ} (hu : u ∈ chainLengths R) : (torusWindowMatrix N ε u R)ᵀ = torusWindowMatrix N ε u R := by
  rcases hu.2.lt_or_eq with h | h
  · have h1 := (ObsEnergy.torusWindowMatrix_posDef (N := N) hε (by linarith) hu.1 h).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  · have e : torusWindowMatrix N ε u R = 0 := by
      funext x y
      rw [torusWindowMatrix, ← h, torusWindowKernel_ofReal N ε u hu.1, sub_self]
      rfl
    rw [e, Matrix.transpose_zero]

theorem continuousOn_window (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (x y : TorusSite N) : ContinuousOn (fun u => torusWindowMatrix N ε u R x y) (Ioi 0) := fun _ hu =>
  ((Partition.hasDerivAt_torusCutKernel N hε (by linarith) hu (x - y)).continuousAt.sub continuousAt_const).continuousWithinAt

/-! ### The two reduced noises -/

omit [MeasurableSpace Ω] in
/-- The terms with `φ` cancel (line 2983). -/
theorem coarseNoise_eq (hS : (torusWindowMatrix N ε r R).PosDef) (u : ℝ) :
    coarseNoise N ε r R h H u = reduced (torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹) r (chainNoise N ε R h φ H) u := by
  have hu : IsUnit (torusWindowMatrix N ε r R).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  funext ω
  change _ = chainNoise N ε R h φ H u ω - _ *ᵥ chainNoise N ε R h φ H r ω
  rw [coarseNoise, chainNoise_eq, chainNoise_eq, Matrix.mulVec_sub _ (H r ω - h), Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  abel

omit [MeasurableSpace Ω] in
/-- `h_s - h_r - D_{s,r} φ = ζ_s - ζ_r` (line 2992). -/
theorem fineNoise_eq (hr : 0 < r) (s : ℝ) :
    obsNoise (fun s => torusWindowMatrix N ε s (ENNReal.ofReal r)) (H r) φ H s = reduced 1 r (chainNoise N ε R h φ H) s := by
  funext ω
  have h1 : obsNoise (fun s => torusWindowMatrix N ε s (ENNReal.ofReal r)) (H r) φ H s ω = H s ω - H r ω - torusWindowMatrix N ε s (ENNReal.ofReal r) *ᵥ φ ω := by
    funext x
    simp only [obsNoise, tsum_fintype, Pi.sub_apply, Matrix.mulVec, dotProduct]
  change _ = chainNoise N ε R h φ H s ω - 1 *ᵥ chainNoise N ε R h φ H r ω
  rw [h1, Matrix.one_mulVec, chainNoise_eq, chainNoise_eq, window_add ε s hr R, Matrix.add_mulVec]
  abel

private theorem of_window (hch : IsTorusChain N ε g lam R h φ H P) :
    IsGaussianNoise (chainLengths R) (fun u v => torusWindowMatrix N ε (max u v) R) (chainNoise N ε R h φ H) P := hch.noise

/-- A reduced noise is a Gaussian noise. -/
private theorem isGaussianNoise_reduced {X : Type} [Fintype X] {S U : Set ℝ} {C C' : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hn : IsGaussianNoise S C ζ P) (hr : r ∈ S)
    (hU : U ⊆ S) (A : ℝ → Matrix X X ℝ) (hA : ∀ x y, ContinuousOn (fun u => A u x y) U)
    (hC : ∀ u ∈ U, ∀ v ∈ U, Matrix.of (C u v) - Matrix.of (C u r) * (A v)ᵀ - A u * Matrix.of (C r v) + A u * Matrix.of (C r r) * (A v)ᵀ = Matrix.of (C' u v)) :
    IsGaussianNoise U C' (fun u => reduced (A u) r ζ u) P := by
  refine ⟨isGaussianProcess_reduced hn hr (fun p : U × X => A p.1) (fun p => ⟨p.1, hU p.1.2⟩) fun p => p.2, fun u hu x => integral_reduced hn hr _ (hU hu) x,
    fun u hu v hv x y => ?_, ?_⟩
  · rw [cov_reduced hn hr _ _ (hU hu) (hU hv), hC u hu v hv]
    rfl
  · filter_upwards [hn.continuous] with ω hω x
    exact ((hω x).mono hU).sub (continuousOn_finsetSum _ fun y _ => (hA x y).mul continuousOn_const)

/-- **The noise of the finer observations** (line 2992): it is centred Gaussian with the covariance `D_{max(s,s'),r}`. -/
theorem fineNoise (hch : IsTorusChain N ε g lam R h φ H P) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    IsGaussianNoise (chainLengths (ENNReal.ofReal r)) (fun s s' => torusWindowMatrix N ε (max s s') (ENNReal.ofReal r))
      (obsNoise (fun s => torusWindowMatrix N ε s (ENNReal.ofReal r)) (H r) φ H) P := by
  have hrc := mem_chainLengths_of_lt hr hrR
  rw [funext (fineNoise_eq (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) hr), chainLengths_ofReal hr]
  refine isGaussianNoise_reduced (of_window hch) hrc (fine_subset hrc) (fun _ => 1) (fun _ _ => continuousOn_const) fun u hu v hv => ?_
  rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, max_eq_right hu.2, max_eq_left hv.2, max_self, window_add ε (max u v) hr R]
  ext x y
  change torusWindowMatrix N ε (max u v) (ENNReal.ofReal r) x y + torusWindowMatrix N ε r R x y - torusWindowMatrix N ε r R x y - torusWindowMatrix N ε r R x y +
    torusWindowMatrix N ε r R x y = torusWindowMatrix N ε (max u v) (ENNReal.ofReal r) x y
  ring

/-- The field and the observations at the lengths in `U` are independent of `(ζ_v - B_v ζ_r)_{v ∈ V}`, if the noise at the lengths in `U` is uncorrelated with these variables. -/
private theorem indepFun_obs (hch : IsTorusChain N ε g lam R h φ H P) (hr : r ∈ chainLengths R) {U V : Set ℝ} (hU : U ⊆ chainLengths R) (hV : V ⊆ chainLengths R)
    (B : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ)
    (h0 : ∀ u ∈ U, ∀ v ∈ V, torusWindowMatrix N ε (max u v) R - torusWindowMatrix N ε (max u r) R * (B v)ᵀ = 0) :
    IndepFun (fun ω => (φ ω, obsPath H U ω)) (obsPath (fun v => reduced (B v) r (chainNoise N ε R h φ H) v) V) P := by
  have hP := hch.isProbabilityMeasure
  let Z := chainNoise N ε R h φ H
  have hm (u : ℝ) (hu : u ∈ chainLengths R) : Measurable (Z u) := measurable_chainNoise hch hu
  have h1 : IndepFun (obsPath Z U) (obsPath (fun v => reduced (B v) r Z v) V) P := by
    have h2 := indepFun_reduced (of_window hch) hm hr hU hV (fun _ => 0) B fun u hu v hv => by
      rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero, add_zero]
      exact h0 u hu v hv
    have e : (fun u => reduced (0 : Matrix (TorusSite N) (TorusSite N) ℝ) r Z u) = Z := by
      funext u ω
      rw [reduced_eq, Matrix.zero_mulVec, sub_zero]
    rwa [e] at h2
  have ev (v : ℝ) (hv : v ∈ chainLengths R) : Measurable fun f : chainLengths R → TorusField N => f ⟨v, hv⟩ := measurable_pi_apply _
  have hB : Measurable fun (f : chainLengths R → TorusField N) (v : V) => f ⟨v, hV v.2⟩ - B v *ᵥ f ⟨r, hr⟩ :=
    Measurable.of_eval fun v => (ev v (hV v.2)).sub ((measurable_mulVec (B v)).comp (ev r hr))
  have hA : Measurable fun (f : chainLengths R → TorusField N) (u : U) => f ⟨u, hU u.2⟩ := Measurable.of_eval fun u => ev u (hU u.2)
  have hZ : Measurable (obsPath Z (chainLengths R)) := Measurable.of_eval fun u => hm u u.2
  have h3 : IndepFun φ (fun ω => (obsPath Z U ω, obsPath (fun v => reduced (B v) r Z v) V ω)) P := hch.indep.comp measurable_id (hA.prodMk hB)
  have h4 : IndepFun (fun ω => (φ ω, obsPath Z U ω)) (obsPath (fun v => reduced (B v) r Z v) V) P := indepFun_prodMk hch.measurable_field (hA.comp hZ) (hB.comp hZ) h3 h1
  have hT : Measurable fun p : TorusField N × (U → TorusField N) => (p.1, fun u : U => h + torusWindowMatrix N ε u R *ᵥ p.1 + p.2 u) :=
    measurable_fst.prodMk (Measurable.of_eval fun u => (((measurable_mulVec (torusWindowMatrix N ε u R)).comp measurable_fst).const_add h).add ((measurable_pi_apply u).comp measurable_snd))
  have h5 := h4.comp hT measurable_id
  have e : (fun p : TorusField N × (U → TorusField N) => (p.1, fun u : U => h + torusWindowMatrix N ε u R *ᵥ p.1 + p.2 u)) ∘ (fun ω => (φ ω, obsPath Z U ω)) =
      fun ω => (φ ω, obsPath H U ω) := by
    funext ω
    refine Prod.ext rfl (funext fun u => ?_)
    exact (obs_eq_chainNoise (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) u ω).symm
  rwa [e] at h5

/-- The noise of the finer observations is independent of the field and of the coarse observations (line 2992). -/
theorem indepFun_fine (hch : IsTorusChain N ε g lam R h φ H P) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    IndepFun (fun ω => (φ ω, obsPath H (coarseLengths r R) ω))
      (obsPath (obsNoise (fun s => torusWindowMatrix N ε s (ENNReal.ofReal r)) (H r) φ H) (chainLengths (ENNReal.ofReal r))) P := by
  have hrc := mem_chainLengths_of_lt hr hrR
  rw [funext (fineNoise_eq (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) hr), chainLengths_ofReal hr]
  refine indepFun_obs hch hrc (coarse_subset hr) (fine_subset hrc) (fun _ => 1) fun u hu v hv => ?_
  rw [Matrix.transpose_one, Matrix.mul_one, max_eq_left (hv.2.trans hu.1), max_eq_left hu.1, sub_self]

/-- **Lemma 9.7(ii), the independence**. -/
theorem indepFun_coarse (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hch : IsTorusChain N ε g lam R h φ H P) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    IndepFun (fun ω => (φ ω, obsPath H (Ioc 0 r) ω)) (obsPath (coarseNoise N ε r R h H) (coarseLengths r R)) P := by
  have hrc := mem_chainLengths_of_lt hr hrR
  have hS := ObsEnergy.torusWindowMatrix_posDef (N := N) hε (by linarith) hr hrR
  have hu : IsUnit (torusWindowMatrix N ε r R).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  rw [funext (coarseNoise_eq (φ := φ) hS)]
  refine indepFun_obs hch hrc (fine_subset hrc) (coarse_subset hr) _ fun u hu' v hv => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, window_transpose hε hε1 hrc, window_transpose hε hε1 (coarse_subset hr hv), max_eq_right (hu'.2.trans hv.1),
    max_eq_right hu'.2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]

/-- **Lemma 9.7(ii), the law of the noise**, with the covariance `D_{max(u,u'),R} - D_{u,R} D_{r,R}⁻¹ D_{u',R}`. -/
theorem isGaussianNoise_coarse (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hch : IsTorusChain N ε g lam R h φ H P) (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    IsGaussianNoise (coarseLengths r R)
      (fun u u' => torusWindowMatrix N ε (max u u') R - torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹ * torusWindowMatrix N ε u' R)
      (coarseNoise N ε r R h H) P := by
  have hrc := mem_chainLengths_of_lt hr hrR
  have hS := ObsEnergy.torusWindowMatrix_posDef (N := N) hε (by linarith) hr hrR
  have hu : IsUnit (torusWindowMatrix N ε r R).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  rw [funext (coarseNoise_eq (φ := φ) hS)]
  refine isGaussianNoise_reduced (of_window hch) hrc (coarse_subset hr) _ (fun x y => ?_) fun u hu' v hv => ?_
  · simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun z _ => ((continuousOn_window hε hε1 x z).mono fun u hu' => hr.trans_le hu'.1).mul continuousOn_const
  · change torusWindowMatrix N ε (max u v) R - torusWindowMatrix N ε (max u r) R * _ - _ * torusWindowMatrix N ε (max r v) R + _ * torusWindowMatrix N ε (max r r) R * _ =
      torusWindowMatrix N ε (max u v) R - torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹ * torusWindowMatrix N ε v R
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, window_transpose hε hε1 hrc, window_transpose hε hε1 (coarse_subset hr hv), max_eq_left hu'.1,
      max_eq_right hv.1, max_self, Matrix.mul_assoc (torusWindowMatrix N ε u R) _ (torusWindowMatrix N ε r R), Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
      ← Matrix.mul_assoc]
    abel

end Chain

/-- **Lemma 9.7(ii), The chain of observations** (`Phi44Eps.ObservationChain.partCoarse.Stmt`). -/
theorem observationChainCoarse : Phi44Eps.ObservationChain.partCoarse.Stmt := by
  intro N _ ε g lam R h hε hε1 _ _ Ω _ P φ H hch r hr hrR
  exact ⟨ObsEnergy.torusWindowMatrix_posDef hε (by linarith) hr hrR, Chain.isGaussianNoise_coarse hε hε1 hch hr hrR, Chain.indepFun_coarse hε hε1 hch hr hrR⟩

end Phi44Eps.Proofs
