module

public import SigmaModel.Proofs.Drift.TorusMatch.RetainedCompare
public import SigmaModel.Proofs.Drift.TorusMatch.CarrierReadout
public import SigmaModel.Proofs.Drift.TorusMatch.CumulantBound
import all SigmaModel.Proofs.Drift.TorusMatch.WindowGeometry
import all SigmaModel.Proofs.Drift.TorusMatch.CarrierReadout
import all SigmaModel.Proofs.Drift.TorusMatch.CumulantBound
import SigmaModel.Proofs.Step.FormalBounds.WickNorm

/-!
# Common-carrier connected window comparison, L2231–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical MeasureTheory ObsTorus ObsTorus.PeriodQuotient
open FormalBoundsEstimates StepEvaluation
open scoped Matrix

noncomputable section

structure WindowMatchData {Γ : Type} [AddGroup Γ] {sf s : ℕ} [NeZero sf] [NeZero s]
    (P : PeriodQuotient Γ Lattice (Site sf sf)) (Q : PeriodQuotient Γ Lattice (Site s s))
    (I : FormalInput Lattice Lattice) (J : FormalInput (Site sf sf) (Site s s))
    (n D : ℕ) (q c B N r : ℝ) : Prop where
  planeFine : I.fine = Periods.plane
  planeCoarse : I.coarse = Periods.plane
  fine : J.fine = Periods.square sf sf
  coarse : J.coarse = Periods.square s s
  projFine : P.proj = J.fine.proj
  projCoarse : Q.proj = J.coarse.proj
  grid : J.grid = I.grid
  dimI : I.n = n
  dimJ : J.n = n
  tailI : WindowTail.TailBounds I D q c B N
  tailJ : WindowTail.TailBounds J D q c B N
  cov : KernelFoldData P P I.ops.cov J.ops.cov
  range : KernelRange Periods.plane id id r I.ops.cov
  psd : (Matrix.of J.ops.cov).PosSemidef
  eval : ∀ (φ : Leg (Site sf sf) (Site s s) → Amb n),
    inner ℝ (φ Leg.pole) (φ Leg.pole) = 1 →
    (∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0) →
      ∀ y j, j ≤ 5 → (J.term j (Q.proj y)).eval φ = (I.term j y).eval (pullLegs P Q φ)

namespace WindowMatchData

variable {Γ : Type} [AddGroup Γ] {sf s : ℕ} [NeZero sf] [NeZero s]
    {P : PeriodQuotient Γ Lattice (Site sf sf)} {Q : PeriodQuotient Γ Lattice (Site s s)}
    {I : FormalInput Lattice Lattice} {J : FormalInput (Site sf sf) (Site s s)}
    {n D : ℕ} {q c B N r : ℝ}
    (h : WindowMatchData P Q I J n D q c B N r)

variable (y : Lattice) (R : ℝ)

/-- The finite set of noise coordinates in the common carrier. -/
abbrev Carrier := planeBall (I.grid.mat *ᵥ y) ((I.grid.side+1)*R)

include h in
private theorem cov_eq
    (hR : 2*((I.grid.side+1)*R)+r < sf) :
    (Matrix.of (fun a b : Carrier (I := I) y R => J.ops.cov (P.proj a.val) (P.proj b.val))) =
      Matrix.of (fun a b : Carrier (I := I) y R => I.ops.cov a b) := by
  ext a b
  exact ball_covariance_fold h.cov (h.projFine.trans (by rw [h.fine])) h.range
    (I.grid.mat *ᵥ y) hR a b

include h in
private theorem carrier_injective (hr : 0 ≤ r) (hR : 2*((I.grid.side+1)*R)+r < sf) :
    Function.Injective (fun a : Carrier (I := I) y R => P.proj a.val) := by
  rw [h.projFine,h.fine]
  exact ball_proj_injective sf _ _ (by linarith)

include h in
private theorem origin_injective (hR : 2*R < s) :
    Set.InjOn Q.proj (planeBall y R : Set Lattice) := by
  intro a ha b hb he
  have hproj : Q.proj = (Periods.square s s).proj := h.projCoarse.trans (by rw [h.coarse])
  exact congrArg Subtype.val
    (ball_proj_injective s y R hR (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩)
      (by simpa [hproj] using he))

include h in
private theorem sample_difference
    (hR : 0 ≤ R) (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (hV : ∀ z, ‖v z‖ ≤ 1)
    (o : Lattice) (ho : o ∈ planeBall y R) (j : ℕ) (hj : j ≤ 5)
    (z : Carrier (I := I) y R × Fin n → ℝ) :
    let W := windowLegs I.grid y R
    let W' := W.image (projectLeg J.fine J.coarse)
    let w := carrierNoise (fun a : Carrier (I := I) y R => P.proj a.val) z
    let F := ((I.term j o).inWindow W).eval (legValue e (v ∘ Q.proj) (w ∘ P.proj))
    let G := ((J.term j (Q.proj o)).inWindow W').eval (legValue e v w)
    |F-G| ≤ Real.exp (-(q/2)*R)*N*noiseSize z^(2*D) := by
  dsimp only
  rw [abs_sub_comm, ← pull_legValue]
  have hb := plane_window_buffer I h.tailI.lawful h.planeFine h.planeCoarse y hR
  have ho' : I.coarse.dist y o ≤ R := by
    rw [h.planeCoarse]
    exact (plane_ball_iff y o R).mp ho
  apply window_term_compare h.projFine h.projCoarse _ (by simp [windowLegs]) o j
    h.tailI.q_pos.le (noiseSize_one_le z) (h.tailI.terms o j hj) (h.tailI.degree o j hj)
    (hb.near o ho').2
  · exact fun φ he ht => h.eval φ he ht o j hj
  · simp [legValue, he]
  · simpa [legValue] using hv
  · exact carrierLeg_bound _ z e he v hV

private noncomputable def carrierCov :
    Matrix (Carrier (I := I) y R) (Carrier (I := I) y R) ℝ :=
  Matrix.of (fun a b => J.ops.cov (P.proj a.val) (P.proj b.val))

private noncomputable def carrierLaw : Measure (Carrier (I := I) y R × Fin n → ℝ) :=
  Bg.gaussianCoords 0 (Matrix.kronecker (carrierCov (P := P) (I := I) (J := J) y R)
    (1 : Matrix (Fin n) (Fin n) ℝ))

private noncomputable def planeSamples (e : Amb n) (v : Site s s → Amb n)
    (o : Lattice) (j : ℕ) (z : Carrier (I := I) y R × Fin n → ℝ) : ℝ :=
  ((I.term j o).inWindow (windowLegs I.grid y R)).eval
    (legValue e (v ∘ Q.proj)
      (carrierNoise (fun a : Carrier (I := I) y R => P.proj a.val) z ∘ P.proj))

private noncomputable def torusSamples (e : Amb n) (v : Site s s → Amb n)
    (o : Lattice) (j : ℕ) (z : Carrier (I := I) y R × Fin n → ℝ) : ℝ :=
  ((J.term j (Q.proj o)).inWindow
    ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))).eval
      (legValue e v (carrierNoise (fun a : Carrier (I := I) y R => P.proj a.val) z))

include h in
private theorem carrier_psd :
    (carrierCov (P := P) (I := I) (J := J) y R).PosSemidef :=
  h.psd.submatrix _

include h in
private theorem carrier_entry_bound (a b : Carrier (I := I) y R) :
    |carrierCov (P := P) (I := I) (J := J) y R a b| ≤ B :=
  covariance_uniform_bound J.fine h.tailJ.c_pos.le h.tailJ.cov _ _

include h in
private theorem carrier_moment (e : Amb n) (he : ‖e‖ = 1) (p : ℕ) :
    Integrable (fun z => noiseSize z^p) (carrierLaw (P := P) (I := I) (J := J) (n := n) y R) ∧
      (∫ z, noiseSize z^p ∂carrierLaw (P := P) (I := I) (J := J) (n := n) y R) ≤
        wickConstant n p B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^p :=
  gaussian_budget_moment e he _ (carrier_psd h y R)
    h.tailJ.B_nonneg (carrier_entry_bound h y R) p

include h in
private theorem torus_window_range (x : Site sf sf)
    (hx : Leg.noise x ∈ (windowLegs I.grid y R).image (projectLeg J.fine J.coarse)) :
    x ∈ Set.range (fun a : Carrier (I := I) y R => P.proj a.val) := by
  rw [h.projFine]
  exact projected_noise_range J.fine J.coarse I.grid y R x hx

include h in
private theorem sample_mean_int (hr : 0 ≤ r) (hR : 2*((I.grid.side+1)*R)+r < sf)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (o : Lattice) (j : ℕ) (hj : j ≤ 5) :
    Integrable (planeSamples (P := P) (Q := Q) (I := I) y R e v o j)
        (carrierLaw (P := P) (I := I) (J := J) (n := n) y R) ∧
      Integrable (torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v o j)
        (carrierLaw (P := P) (I := I) (J := J) (n := n) y R) := by
  let A := Carrier (I := I) y R
  let f : A → Site sf sf := fun a => P.proj a.val
  have hf : Function.Injective f := carrier_injective h y R hr hR
  have hW (z : A × Fin n → ℝ) (a : A) :
      carrierNoise f z (f a) = WithLp.toLp 2 (fun i => z (a,i)) :=
    carrierNoise_apply hf z a
  have hCp : (Matrix.of (fun a b : A => I.ops.cov a.val b.val)).PosSemidef := by
    rw [← cov_eq h y R hR]
    exact carrier_psd h y R
  have hp := (retained_mean I (windowLegs I.grid y R) (Subtype.val : A → Lattice)
    Subtype.val_injective (plane_noise_range I.grid y R) hCp e (v ∘ Q.proj) he
    (fun z => hv (Q.proj z)) (fun z => carrierNoise f z ∘ P.proj) hW o j hj).1
  have hq := (retained_mean J ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
    f hf (torus_window_range h y R) (carrier_psd h y R) e v he hv
    (carrierNoise f) hW (Q.proj o) j hj).1
  rw [← cov_eq h y R hR] at hp
  exact ⟨hp,hq⟩

include h in
private theorem sample_product_int (hr : 0 ≤ r) (hR : 2*((I.grid.side+1)*R)+r < sf)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (o : Lattice) (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    Integrable (fun z => planeSamples (P := P) (Q := Q) (I := I) y R e v y i z *
      planeSamples (P := P) (Q := Q) (I := I) y R e v o j z)
        (carrierLaw (P := P) (I := I) (J := J) (n := n) y R) ∧
      Integrable (fun z => torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v y i z *
        torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v o j z)
        (carrierLaw (P := P) (I := I) (J := J) (n := n) y R) := by
  let A := Carrier (I := I) y R
  let f : A → Site sf sf := fun a => P.proj a.val
  have hf : Function.Injective f := carrier_injective h y R hr hR
  have hW (z : A × Fin n → ℝ) (a : A) :
      carrierNoise f z (f a) = WithLp.toLp 2 (fun i => z (a,i)) :=
    carrierNoise_apply hf z a
  have hCp : (Matrix.of (fun a b : A => I.ops.cov a.val b.val)).PosSemidef := by
    rw [← cov_eq h y R hR]
    exact carrier_psd h y R
  have hp := (retained_cov I (windowLegs I.grid y R) (Subtype.val : A → Lattice)
    Subtype.val_injective (plane_noise_range I.grid y R) hCp e (v ∘ Q.proj) he
    (fun z => hv (Q.proj z)) (fun z => carrierNoise f z ∘ P.proj) hW y o i j hi hj).1
  have hq := (retained_cov J ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
    f hf (torus_window_range h y R) (carrier_psd h y R) e v he hv
    (carrierNoise f) hW (Q.proj y) (Q.proj o) i j hi hj).1
  rw [← cov_eq h y R hR] at hp
  exact ⟨hp,hq⟩

include h in
private theorem sample_bounds (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hV : ∀ z, ‖v z‖ ≤ 1) (o : Lattice) (j : ℕ) (hj : j ≤ 5)
    (z : Carrier (I := I) y R × Fin n → ℝ) :
    |planeSamples (P := P) (Q := Q) (I := I) y R e v o j z| ≤ N*noiseSize z^(2*D) ∧
      |torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v o j z| ≤
        N*noiseSize z^(2*D) := by
  let f : Carrier (I := I) y R → Site sf sf := fun a => P.proj a.val
  have hφ := carrierLeg_bound f z e he v hV
  have hφ' (a : Leg Lattice Lattice) :
      ‖legValue e (v ∘ Q.proj) (carrierNoise f z ∘ P.proj) a‖ ≤ noiseSize z := by
    cases a with
    | pole => exact hφ .pole
    | out y => exact hφ (.out (Q.proj y))
    | noise x => exact hφ (.noise (P.proj x))
  refine ⟨window_value_bound I o h.tailI.q_pos.le (noiseSize_one_le z)
    (h.tailI.terms o j hj) (h.tailI.degree o j hj) _ _ hφ', ?_⟩
  exact window_value_bound J (Q.proj o) h.tailJ.q_pos.le (noiseSize_one_le z)
    (h.tailJ.terms _ j hj) (h.tailJ.degree _ j hj) _ _ hφ

include h in
private theorem samples (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hshort : 2*((I.grid.side+1)*R)+r < sf)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (hV : ∀ z, ‖v z‖ ≤ 1) :
    RetainedSamples (carrierLaw (P := P) (I := I) (J := J) (n := n) y R)
      (planeBall y R) y N (Real.exp (-(q/2)*R)*N)
      (fun z => noiseSize z^(2*D)) (planeSamples (P := P) (Q := Q) (I := I) y R e v)
      (torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v) := by
  have hm := carrier_moment h y R e he (2*D)
  have hm₂ := carrier_moment h y R e he ((2*D)*2)
  refine ⟨h.tailI.N_nonneg, mul_nonneg (Real.exp_nonneg _) h.tailI.N_nonneg, ?_, hm.1, ?_,
    ExpLocalTerms.centre_mem_ball y hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact pow_nonneg (zero_le_one.trans (noiseSize_one_le z)) _
  · simpa only [pow_mul] using hm₂.1
  · intro o _ j hj
    exact (sample_mean_int h y R hr hshort e he v hv o j hj).1
  · intro o _ j hj
    exact (sample_mean_int h y R hr hshort e he v hv o j hj).2
  · intro o _ i hi j hj
    exact (sample_product_int h y R hr hshort e he v hv o i j hi hj).1
  · intro o _ i hi j hj
    exact (sample_product_int h y R hr hshort e he v hv o i j hi hj).2
  · intro o _ j hj z
    exact (sample_bounds h y R e he v hV o j hj z).1
  · intro o _ j hj z
    exact (sample_bounds h y R e he v hV o j hj z).2
  · intro o ho j hj z
    exact sample_difference h y R hR e he v hv hV o ho j hj z

include h in
private theorem plane_cumulant_eval (hr : 0 ≤ r)
    (hR : 2*((I.grid.side+1)*R)+r < sf)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (j : ℕ) (hj : j ≤ 5) :
    (I.windowMoment (windowLegs I.grid y R) (planeBall y R) y j).eval
      (legValue e (v ∘ Q.proj) 0) =
        retainedCumulant (carrierLaw (P := P) (I := I) (J := J) (n := n) y R)
          (planeBall y R) y j (planeSamples (P := P) (Q := Q) (I := I) y R e v) := by
  let A := Carrier (I := I) y R
  let f : A → Site sf sf := fun a => P.proj a.val
  have hf : Function.Injective f := carrier_injective h y R hr hR
  have hW (z : A × Fin n → ℝ) (a : A) :
      carrierNoise f z (f a) = WithLp.toLp 2 (fun i => z (a,i)) :=
    carrierNoise_apply hf z a
  have hCp : (Matrix.of (fun a b : A => I.ops.cov a.val b.val)).PosSemidef := by
    rw [← cov_eq h y R hR]
    exact carrier_psd h y R
  have hp := windowed_moment_eval I (windowLegs I.grid y R) (planeBall y R) y j hj
    (Subtype.val : A → Lattice) Subtype.val_injective (plane_noise_range I.grid y R)
    hCp h.dimI e (v ∘ Q.proj) he (fun z => hv (Q.proj z))
    (fun z => carrierNoise f z ∘ P.proj) hW
  dsimp only at hp
  rw [← cov_eq h y R hR] at hp
  exact hp

include h in
private theorem torus_cumulant_eval (hr : 0 ≤ r)
    (hR : 2*((I.grid.side+1)*R)+r < sf) (hQ : 2*R < s)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (j : ℕ) (hj : j ≤ 5) :
    (J.windowMoment ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
      ((planeBall y R).image Q.proj) (Q.proj y) j).eval (legValue e v 0) =
        retainedCumulant (carrierLaw (P := P) (I := I) (J := J) (n := n) y R)
          (planeBall y R) y j (torusSamples (P := P) (Q := Q) (I := I) (J := J) y R e v) := by
  let A := Carrier (I := I) y R
  let f : A → Site sf sf := fun a => P.proj a.val
  have hf : Function.Injective f := carrier_injective h y R hr hR
  have hW (z : A × Fin n → ℝ) (a : A) :
      carrierNoise f z (f a) = WithLp.toLp 2 (fun i => z (a,i)) :=
    carrierNoise_apply hf z a
  have hq := windowed_moment_eval J
    ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
    ((planeBall y R).image Q.proj) (Q.proj y) j hj f hf (torus_window_range h y R)
    (carrier_psd h y R) h.dimJ e v he hv (carrierNoise f) hW
  dsimp only at hq
  rw [hq, Finset.sum_image (fun a ha b hb eq => origin_injective h y R hQ ha hb eq)]
  rfl

include h in
/-- Per-origin comparison of the total retained Wick sums on the common
finite noise carrier. -/
theorem window_cumulant_bound (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hshort : 2*((I.grid.side+1)*R)+r < sf) (hQ : 2*R < s)
    (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (hV : ∀ z, ‖v z‖ ≤ 1)
    (j : ℕ) (hj : j ≤ 5) :
    let M₁ := wickConstant n (2*D) B * (1+Fintype.card (Carrier (I := I) y R) : ℝ)^(2*D)
    let M₂ := wickConstant n ((2*D)*2) B *
      (1+Fintype.card (Carrier (I := I) y R) : ℝ)^((2*D)*2)
    |(I.windowMoment (windowLegs I.grid y R) (planeBall y R) y j).eval
      (legValue e (v ∘ Q.proj) 0) -
      (J.windowMoment ((windowLegs I.grid y R).image (projectLeg J.fine J.coarse))
        ((planeBall y R).image Q.proj) (Q.proj y) j).eval (legValue e v 0)| ≤
      Real.exp (-(q/2)*R)*N * (M₁ + 6*(planeBall y R).card*N*(M₂+M₁^2)) := by
  dsimp only
  rw [plane_cumulant_eval h y R hr hshort e he v hv j hj,
    torus_cumulant_eval h y R hr hshort hQ e he v hv j hj]
  have hs := retained_cumulant_error (samples h y R hr hR hshort e he v hv hV) j hj
  refine hs.trans ?_
  have hm := (carrier_moment h y R e he (2*D)).2
  have hm₂ := (carrier_moment h y R e he ((2*D)*2)).2
  have hm₀ : 0 ≤ ∫ z, noiseSize z^(2*D) ∂carrierLaw (P := P) (I := I) (J := J) (n := n) y R :=
    integral_nonneg fun z => pow_nonneg (zero_le_one.trans (noiseSize_one_le z)) _
  have hN := h.tailI.N_nonneg
  have hE : 0 ≤ Real.exp (-(q/2)*R)*N := mul_nonneg (Real.exp_nonneg _) hN
  gcongr
  all_goals first | exact hm | simpa only [← pow_mul] using hm₂

end WindowMatchData

end

end SigmaModel.DriftTorusMatch


