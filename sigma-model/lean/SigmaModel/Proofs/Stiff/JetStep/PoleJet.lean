module

public import SigmaModel.Proofs.Stiff.JetStep.Pole
public import SigmaModel.Statements.Drift.Ward

/-!
# Finite tensor identities for the pole jets

For `ReferenceJetStep` (P2:L3009–3017). The pole jets of a smooth, symmetric, rotation
invariant energy are multilinear, translation invariant and symmetric, their second jet is
the scalar Hessian, and together with it they satisfy the finite Ward identity.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open Filter SigmaModel.DriftWard CompactLocalCentres SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

variable {s d m : ℕ} [NeZero s] {τ : ℝ} {U : Config (Site s s) (d + 1) → ℝ}

omit [NeZero s] in
theorem pole_multilinear [NeZero s] (U : Config (Site s s) (d + 1) → ℝ)
    (I : Fin m → Site s s) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, (poleJet U : DriftTensor d (Site s s) m) I w = A w :=
  ⟨(iteratedFDeriv ℝ m (poleEnergy U) 0).compContinuousLinearMap
    fun i => ContinuousLinearMap.single ℝ (fun _ : Site s s => Amb d) (I i), fun _ => rfl⟩

theorem pole_symmetric (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (I : Fin m → Site s s) (w : Fin m → Amb d) (σ : Equiv.Perm (Fin m)) :
    (poleJet U : DriftTensor d (Site s s) m) (I ∘ σ) (w ∘ σ) = poleJet U I w :=
  iteratedFDeriv_perm (contDiffAt_poleEnergy hτ hU m) (fun i => Pi.single (I i) (w i)) σ

omit [NeZero s] in
private theorem extension_translate
    (hS : ∀ a, ∀ q ∈ chart τ, U (fun x => q (x + a)) = U q)
    (a : Site s s) {v : Site s s → Amb (d + 1)} (hv : v ∈ ambientChart (chart τ)) :
    normalizedExtension U (fun x => v (x + a)) = normalizedExtension U v := by
  obtain ⟨h0, hm⟩ := hv
  unfold normalizedExtension
  rw [dite_eq_left (fun x => h0 (x + a)), dite_eq_left h0]
  exact hS a _ hm

theorem pole_translate (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hS : ReferenceSymmetry τ U) (a : Site s s) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    (poleJet U : DriftTensor d (Site s s) m) (fun i => a + I i) w = poleJet U I w := by
  let L : (Site s s → Amb d) →L[ℝ] (Site s s → Amb d) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (x + a)
  have he : poleEnergy U ∘ L =ᶠ[𝓝 0] poleEnergy U := by
    filter_upwards [eventually_chartField (s := s) (d := d) hτ] with u hu
    exact extension_translate hS.1 a hu.2
  have hf : ContDiffAt ℝ m (poleEnergy U) (L 0) := by
    rw [map_zero]
    exact contDiffAt_poleEnergy hτ hU m
  have h := iterated_linear_precomp L (x := 0) (j := m) (f := poleEnergy U) hf
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, map_zero] at h
  have h' := DFunLike.congr_fun h (fun i => Pi.single (a + I i) (w i))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h'
  have hL : (fun i => L (Pi.single (a + I i) (w i))) =
      fun i => (Pi.single (I i) (w i) : Site s s → Amb d) := by
    funext i x
    change (Pi.single (a + I i) (w i) : Site s s → Amb d) (x + a) = _
    simp only [Pi.single_apply, add_comm x a, add_right_inj]
  rw [hL] at h'
  exact h'

omit [NeZero s] in
private theorem unit_smul_eq {n : ℕ} (v : Amb n) (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : r • v ≠ 0) : unitSpin (r • v) h = unitSpin v hv := by
  apply Subtype.ext
  change hat (r • v) = hat v
  rw [hat, hat, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_comm r⁻¹,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- The differential of a normalized extension annihilates radial directions. -/
private theorem fderiv_radial {v : Site s s → Amb (d + 1)}
    (hv : ∀ x, v x ≠ 0) (hd : DifferentiableAt ℝ (normalizedExtension U) v)
    (r : Site s s → ℝ) :
    fderiv ℝ (normalizedExtension U) v (fun x => r x • v x) = 0 := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hγ : HasDerivAt (fun (t : ℝ) x => (1 + t * r x) • v x) (fun x => r x • v x) 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    simpa using ((hid.mul_const (r x)).const_add 1).smul_const (v x)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < 1 + t * r x := by
    rw [eventually_all]
    intro x
    have hc : ContinuousAt (fun t : ℝ => 1 + t * r x) 0 := by fun_prop
    exact hc.preimage_mem_nhds (Ioi_mem_nhds (by simp))
  have hconst : (normalizedExtension U ∘ fun (t : ℝ) x => (1 + t * r x) • v x) =ᶠ[𝓝 0]
      fun _ => normalizedExtension U v := by
    filter_upwards [hpos] with t ht
    have h1 : ∀ x, (1 + t * r x) • v x ≠ 0 := fun x => smul_ne_zero (ht x).ne' (hv x)
    rw [Function.comp_apply]
    unfold normalizedExtension
    rw [dite_eq_left h1, dite_eq_left hv]
    congr 1
    funext x
    exact unit_smul_eq _ (hv x) (ht x) (h1 x)
  have h0 : HasFDerivAt (normalizedExtension U) (fderiv ℝ (normalizedExtension U) v)
      (fun x => (1 + (0 : ℝ) * r x) • v x) := by
    simpa using hd.hasFDerivAt
  exact (h0.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hasDerivAt_const (0 : ℝ) (normalizedExtension U v)).congr_of_eventuallyEq hconst)

private theorem fderiv_poleEnergy
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    {u : Site s s → Amb d} (hu : (∀ x, ‖u x‖ < 1) ∧
      (fun x => driftChart (u x)) ∈ ambientChart (chart (n := d + 1) (R := s) τ))
    (b : Site s s → Amb d) :
    fderiv ℝ (poleEnergy U) u b =
      fderiv ℝ (normalizedExtension U) (fun x => driftChart (u x))
        (fun x => transverse d (b x +
          (inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2)) • u x)) := by
  set F := normalizedExtension U
  set Φ : Site s s → Amb (d + 1) := fun x => driftChart (u x) with hΦ
  have hF : DifferentiableAt ℝ F Φ := (contDiffAt_extension hU hu.2 1).differentiableAt
    (by simp)
  have hf : DifferentiableAt ℝ (poleEnergy U) u := by
    refine (show DifferentiableAt ℝ F Φ from hF).comp
      (f := fun (u : Site s s → Amb d) x => driftChart (u x)) u ?_
    exact (contDiffAt_chartField (n := 1) hu.1).differentiableAt (by simp)
  set D : Site s s → Amb (d + 1) := fun x => transverse d (b x) -
    (inner ℝ (u x) (b x) / chartHeight (u x)) • (poleSpin d : Amb (d + 1)) with hD
  have hline : HasDerivAt (fun (t : ℝ) x => driftChart ((u + t • b) x)) D 0 :=
    hasDerivAt_pi.2 fun x => driftChart_deriv (hu.1 x) (b x)
  have hF0 : HasFDerivAt F (fderiv ℝ F Φ) (fun x => driftChart ((u + (0 : ℝ) • b) x)) := by
    simpa [hΦ] using hF.hasFDerivAt
  have h1 := hF0.comp_hasDerivAt (0 : ℝ) hline
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hl : HasDerivAt (fun t : ℝ => u + t • b) b 0 := by
    simpa using (hid.smul_const b).const_add u
  have hf0 : HasFDerivAt (poleEnergy U) (fderiv ℝ (poleEnergy U) u) (u + (0 : ℝ) • b) := by
    simpa using hf.hasFDerivAt
  have h2 := hf0.comp_hasDerivAt (0 : ℝ) hl
  rw [h2.unique h1]
  have hp (x : Site s s) : 0 < 1 - ‖u x‖ ^ 2 := by
    nlinarith [norm_nonneg (u x), hu.1 x]
  have hsplit : D = (fun x => transverse d (b x +
        (inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2)) • u x)) +
      fun x => (-(inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2))) • Φ x := by
    funext x
    have h0 : chartHeight (u x) ≠ 0 := (Real.sqrt_pos.2 (hp x)).ne'
    have h2 : (1 - ‖u x‖ ^ 2) = chartHeight (u x) ^ 2 := (Real.sq_sqrt (hp x).le).symm
    have h3 : inner ℝ (u x) (b x) / chartHeight (u x) =
        inner ℝ (u x) (b x) / chartHeight (u x) ^ 2 * chartHeight (u x) := by
      field_simp
    simp only [hD, hΦ, Pi.add_apply, map_add, map_smul, h2, driftChart_eq (u x)]
    rw [h3]
    module
  have h0 : ∀ x, Φ x ≠ 0 := hu.2.1
  have hr := fderiv_radial h0 hF (fun x => -(inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2)))
  rw [hsplit, map_add, hr, add_zero]

/-- The second pole jet is the scalar Hessian. -/
theorem pole_hessian (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    {K : Matrix (Site s s) (Site s s) ℝ} (hK : IsScalarHessian U K) :
    (poleJet U : DriftTensor d (Site s s) 2) =
      fun I w => K (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
  funext I w
  set F := normalizedExtension U with hFdef
  let a : Site s s → Amb d := Pi.single (I 0) (w 0)
  let b : Site s s → Amb d := Pi.single (I 1) (w 1)
  have hsingle : (fun i => (Pi.single (I i) (w i) : Site s s → Amb d)) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  change iteratedFDeriv ℝ 2 (poleEnergy U) 0 (fun i => Pi.single (I i) (w i)) = _
  rw [hsingle, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let Φ : (Site s s → Amb d) → Site s s → Amb (d + 1) := fun u x => driftChart (u x)
  let ι : (Site s s → Amb d) →L[ℝ] (Site s s → Amb (d + 1)) :=
    ContinuousLinearMap.pi fun x => (transverse d).comp (ContinuousLinearMap.proj x)
  let c : (Site s s → Amb d) → Site s s → Amb d := fun u x =>
    (inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2)) • u x
  have hev : (fun u => fderiv ℝ (poleEnergy U) u b) =ᶠ[𝓝 0]
      fun u => fderiv ℝ F (Φ u) (ι (b + c u)) := by
    filter_upwards [eventually_chartField (s := s) (d := d) hτ] with u hu
    exact fderiv_poleEnergy hU hu b
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (poleEnergy U)) 0 :=
    ((contDiffAt_poleEnergy hτ hU 2).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have hmem : Φ 0 ∈ ambientChart (chart (n := d + 1) (R := s) τ) := chartField_zero_mem hτ
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) (Φ 0) :=
    ((contDiffAt_extension hU hmem 2).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)
  have hΦ : HasFDerivAt Φ ι 0 := by
    refine hasFDerivAt_pi'' fun x => ?_
    have h1 : DifferentiableAt ℝ (driftChart : Amb d → Amb (d + 1)) 0 :=
      (contDiffAt_driftChart (n := 1) (by simp)).differentiableAt (by simp)
    have h2 : fderiv ℝ (driftChart : Amb d → Amb (d + 1)) 0 = transverse d := by
      ext1 v
      have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
      have hl : HasDerivAt (fun t : ℝ => (0 : Amb d) + t • v) v 0 := by
        simpa using (hid.smul_const v).const_add (0 : Amb d)
      have h0 : HasFDerivAt (driftChart : Amb d → Amb (d + 1))
          (fderiv ℝ driftChart 0) ((0 : Amb d) + (0 : ℝ) • v) := by
        simpa using h1.hasFDerivAt
      have h5 := h0.comp_hasDerivAt (0 : ℝ) hl
      rw [Function.comp_def] at h5
      have h := h5.unique (driftChart_deriv (u := (0 : Amb d)) (by simp) v)
      simpa using h
    have h3 : HasFDerivAt (driftChart : Amb d → Amb (d + 1)) (transverse d)
        ((0 : Site s s → Amb d) x) := h2 ▸ h1.hasFDerivAt
    exact h3.comp (0 : Site s s → Amb d)
      (ContinuousLinearMap.proj x : (Site s s → Amb d) →L[ℝ] Amb d).hasFDerivAt
  have hc : HasFDerivAt c (0 : (Site s s → Amb d) →L[ℝ] (Site s s → Amb d)) 0 := by
    refine hasFDerivAt_pi'' fun x => ?_
    have hp : HasFDerivAt (fun u : Site s s → Amb d => u x)
        (ContinuousLinearMap.proj x : (Site s s → Amb d) →L[ℝ] Amb d) 0 :=
      (ContinuousLinearMap.proj x : (Site s s → Amb d) →L[ℝ] Amb d).hasFDerivAt
    have hq : DifferentiableAt ℝ
        (fun u : Site s s → Amb d => inner ℝ (u x) (b x) / (1 - ‖u x‖ ^ 2)) 0 := by
      have h1 : DifferentiableAt ℝ (fun u : Site s s → Amb d => inner ℝ (u x) (b x)) 0 :=
        DifferentiableAt.inner ℝ hp.differentiableAt (differentiableAt_const (b x))
      have h2 : DifferentiableAt ℝ (fun u : Site s s → Amb d => 1 - ‖u x‖ ^ 2) 0 :=
        (hp.differentiableAt.norm_sq ℝ).const_sub 1
      simp only [div_eq_mul_inv]
      exact h1.mul (h2.inv (by simp))
    refine (hq.hasFDerivAt.smul hp).congr_fderiv ?_
    ext1 v
    simp
  have hc0 : c 0 = 0 := by
    funext x
    simp [c]
  have h1 : HasFDerivAt (fun u => fderiv ℝ F (Φ u))
      ((fderiv ℝ (fderiv ℝ F) (Φ 0)).comp ι) 0 :=
    hF2.hasFDerivAt.comp 0 hΦ
  have h2 : HasFDerivAt (fun u => ι (b + c u))
      (0 : (Site s s → Amb d) →L[ℝ] (Site s s → Amb (d + 1))) 0 := by
    have h := ι.hasFDerivAt.comp (0 : Site s s → Amb d) (hc.const_add b)
    rwa [ContinuousLinearMap.comp_zero] at h
  have h3 := (h1.clm_apply h2).congr_of_eventuallyEq hev
  have h4 : HasFDerivAt (fun u => fderiv ℝ (poleEnergy U) u b)
      ((fderiv ℝ (fderiv ℝ (poleEnergy U)) 0).flip b) 0 := by
    have h := hf2.hasFDerivAt.clm_apply
      (hasFDerivAt_const b (0 : Site s s → Amb d))
    simpa using h
  have h5 := DFunLike.congr_fun (h4.unique h3) a
  rw [ContinuousLinearMap.flip_apply] at h5
  rw [h5]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, hc0, add_zero]
  have hj := hK (poleSpin d) (I 0) (I 1)
    ⟨transverse d (w 0), Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (inner_pole_transverse _)⟩
    ⟨transverse d (w 1), Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (inner_pole_transverse _)⟩
  rw [inner_transverse] at hj
  rw [← hj]
  unfold jet
  rw [iteratedFDeriv_two_apply]
  have hι (x : Site s s) (v : Amb d) :
      ι (Pi.single x v) = Pi.single x (transverse d v) := by
    funext z
    change transverse d ((Pi.single x v : Site s s → Amb d) z) = _
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h0 : Φ 0 = fun _ => (poleSpin d : Amb (d + 1)) := by
    funext x
    exact driftChart_zero
  simp only [a, b, hι, h0]
  rfl

/-- The pole jets and the scalar Hessian satisfy the finite Ward identity. -/
theorem pole_ward (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hrot : ∀ a : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1), ∀ q ∈ chart τ, U (rotConfig a q) = U q)
    {K : Matrix (Site s s) (Site s s) ℝ} (hK : IsScalarHessian U K) :
    HasDriftWard (⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site s s)) := by
  have h2 := pole_hessian hτ hU hK
  have key (k : ℕ) (hk : k = 3 ∨ k = 5) :
      HasDriftWardAt (⟨K, poleJet U, poleJet U⟩ : DriftTensors d (Site s s)) k := by
    intro I u w
    refine finite_ward_of_smooth (f := poleEnergy U) (contDiffAt_poleEnergy hτ hU _)
      (poleEnergy_even hτ hrot) (poleEnergy_rotation hτ hU hrot w) hk (fun l hl => ?_) I u
    have h : l = 1 ∨ l = 3 ∨ l = 5 := by omega
    rcases h with rfl | rfl | rfl
    · exact h2.symm
    · rfl
    · rfl
  exact ⟨key 3 (Or.inl rfl), key 5 (Or.inr rfl)⟩

theorem pole_const_mul (hτ : 0 < τ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (c : ℝ) (I : Fin m → Site s s) (w : Fin m → Amb d) :
    (poleJet (fun V => c * U V) : DriftTensor d (Site s s) m) I w =
      c * (poleJet U : DriftTensor d (Site s s) m) I w := by
  have he : poleEnergy (fun V : Config (Site s s) (d + 1) => c * U V) =
      fun u => c • poleEnergy U u := by
    funext u
    unfold poleEnergy normalizedExtension
    split_ifs <;> simp
  change iteratedFDeriv ℝ m (poleEnergy fun V => c * U V) 0 _ =
    c * iteratedFDeriv ℝ m (poleEnergy U) 0 _
  rw [he, iteratedFDeriv_const_smul_apply' (contDiffAt_poleEnergy hτ hU m)]
  rfl

end

end SigmaModel.ReferenceJetStep
