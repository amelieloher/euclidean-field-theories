module

public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate
public import SigmaModel.Proofs.Moves.IncrementDiff.Proof
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A regular energy along the projected flows (P2:L1541–1547, L1732–1737)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The derivatives of a regular energy along the flow of finitely many spins are bounded by a
polynomial in their number, uniformly in the torus. This gives the error of the computed slope
and curvature, and the dependence of the energy on the spins of a finite set.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set
open scoped InnerProductSpace

namespace SigmaModel.CompactTerminalSelectors

variable {n R : ℕ} [NeZero R]

/-! ### The flow of one spin -/

theorem flow_vel_le (η : ℝ) (z q : Sph n) (t : ℝ) :
    ‖η • ((z : Amb n) - ⟪(z : Amb n), projectedFlow η t z q⟫_ℝ • projectedFlow η t z q)‖ ≤
      2 * |η| := by
  have h1 : ‖projectedFlow η t z q‖ = 1 := projectedFlow_norm η t z q
  have h2 : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  have h3 : |⟪(z : Amb n), projectedFlow η t z q⟫_ℝ| ≤ 1 := by
    simpa [h1, h2] using abs_real_inner_le_norm (z : Amb n) (projectedFlow η t z q)
  rw [norm_smul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_smul, h1, h2, mul_one, Real.norm_eq_abs]
  linarith

/-- The displacement of a spin is at most twice the flow time. -/
theorem flow_disp (η : ℝ) (z q : Sph n) (t : ℝ) :
    ‖projectedFlow η t z q - q‖ ≤ 2 * |η| * |t| := by
  have key : ‖projectedFlow η t z q - projectedFlow η 0 z q‖ ≤ 2 * |η| * |t - 0| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * |η|)
      (f := fun t => projectedFlow η t z q) (s := Set.univ)
      (fun x _ => (projectedFlow_deriv η x z q).hasDerivWithinAt)
      (fun x _ => flow_vel_le η z q x) convex_univ (mem_univ 0) (mem_univ t)
    simpa [Real.norm_eq_abs] using h
  rwa [projectedFlow_zero, sub_zero] at key

/-- The flow of one spin is Lipschitz in the spin. -/
theorem flow_lip_exp (η t : ℝ) (z q q' : Sph n) :
    ‖projectedFlow η t z q - projectedFlow η t z q'‖ ≤
      Real.exp (2 * |η * t|) * ‖(q : Amb n) - q'‖ := by
  set a := η * t with had
  have h2 : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  have hc : ∀ v : Sph n, |⟪(z : Amb n), (v : Amb n)⟫_ℝ| ≤ 1 := fun v => by
    simpa [h2] using abs_real_inner_le_norm (z : Amb n) (v : Amb n)
  set d : Sph n → ℝ := fun v => Real.cosh a + ⟪(z : Amb n), (v : Amb n)⟫_ℝ * Real.sinh a with hd
  set N : Sph n → Amb n := fun v => (v : Amb n) +
    (⟪(z : Amb n), (v : Amb n)⟫_ℝ * (Real.cosh a - 1) + Real.sinh a) • (z : Amb n) with hN
  have hPhi : ∀ v : Sph n, projectedFlow η t z v = (d v)⁻¹ • N v := by
    intro v
    simp only [projectedFlow, hd, hN, ← had]
    congr 1
    module
  have hpos : ∀ v, 0 < d v := fun v => MovesInitialSelectors.flow_den_pos a z v
  have hNn : ∀ v, ‖N v‖ = d v := by
    intro v
    have h := projectedFlow_norm η t z v
    rw [hPhi, norm_smul, norm_inv, Real.norm_of_nonneg (hpos v).le] at h
    rw [inv_mul_eq_div] at h
    exact (div_eq_one_iff_eq (hpos v).ne').mp h
  have hexp : Real.cosh a + |Real.sinh a| = Real.exp |a| := by
    rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
  have hexp' : Real.cosh a - |Real.sinh a| = Real.exp (-|a|) := by
    rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_sub_sinh]
  have hdl : Real.exp (-|a|) ≤ d q := by
    have h3 : |⟪(z : Amb n), (q : Amb n)⟫_ℝ * Real.sinh a| ≤ |Real.sinh a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc q)
    have h5 := (abs_le.mp h3).1
    simp only [hd]
    linarith
  have hinner : |⟪(z : Amb n), (q : Amb n)⟫_ℝ - ⟪(z : Amb n), (q' : Amb n)⟫_ℝ| ≤
      ‖(q : Amb n) - q'‖ := by
    rw [← inner_sub_right]
    simpa [h2] using abs_real_inner_le_norm (z : Amb n) ((q : Amb n) - q')
  have hch : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have hNN : ‖N q - N q'‖ ≤ Real.cosh a * ‖(q : Amb n) - q'‖ := by
    have he : N q - N q' = ((q : Amb n) - q') +
        ((⟪(z : Amb n), (q : Amb n)⟫_ℝ - ⟪(z : Amb n), (q' : Amb n)⟫_ℝ) *
          (Real.cosh a - 1)) • (z : Amb n) := by
      simp only [hN]
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, h2, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hch)]
    nlinarith [mul_le_mul_of_nonneg_right hinner (sub_nonneg.mpr hch),
      norm_nonneg ((q : Amb n) - q')]
  have hdd : |d q' - d q| ≤ |Real.sinh a| * ‖(q : Amb n) - q'‖ := by
    have he : d q' - d q = -((⟪(z : Amb n), (q : Amb n)⟫_ℝ - ⟪(z : Amb n), (q' : Amb n)⟫_ℝ) *
        Real.sinh a) := by
      simp only [hd]
      ring
    rw [he, abs_neg, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
  have he : projectedFlow η t z q - projectedFlow η t z q' =
      (d q)⁻¹ • ((N q - N q') + (d q' - d q) • projectedFlow η t z q') := by
    have h1 : d q' • projectedFlow η t z q' = N q' := by
      rw [hPhi, smul_inv_smul₀ (hpos q').ne']
    have h3 : (d q)⁻¹ • d q • projectedFlow η t z q' = projectedFlow η t z q' :=
      inv_smul_smul₀ (hpos q).ne' _
    rw [hPhi q, sub_smul, h1]
    conv_lhs => rw [← h3]
    module
  rw [he, norm_smul, norm_inv, Real.norm_of_nonneg (hpos q).le]
  refine (inv_mul_le_iff₀ (hpos q)).mpr ((norm_add_le _ _).trans ?_)
  rw [norm_smul, projectedFlow_norm, mul_one, Real.norm_eq_abs]
  have h5 : ‖N q - N q'‖ + |d q' - d q| ≤ Real.exp |a| * ‖(q : Amb n) - q'‖ := by
    rw [← hexp, add_mul]
    exact add_le_add hNN hdd
  refine h5.trans ?_
  have h6 : Real.exp |a| = Real.exp (-|a|) * Real.exp (2 * |a|) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h6, mul_assoc]
  exact mul_le_mul_of_nonneg_right hdl
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- The flow of one spin is `2`-Lipschitz for short times. -/
theorem flow_lip (η t : ℝ) (ha : |η * t| ≤ 1 / 8) (z q q' : Sph n) :
    ‖projectedFlow η t z q - projectedFlow η t z q'‖ ≤ 2 * ‖(q : Amb n) - q'‖ := by
  refine (flow_lip_exp η t z q q').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : Real.exp (2 * |η * t|) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
  have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
  exact h1.trans (h3.trans (by norm_num))

/-- The first three time derivatives of the flow of one spin. -/
theorem flow_jets {η : ℝ} (hη : |η| ≤ 1) (z q : Sph n) (t : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hi3 : i ≤ 3) : ‖iteratedDeriv i (fun t => projectedFlow η t z q) t‖ ≤ 4 ^ i := by
  set F : ℝ → Amb n := fun t => projectedFlow η t z q with hF
  have h1 : ∀ t, ‖F t‖ = 1 := fun t => projectedFlow_norm η t z q
  have h2 : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  have hin : ∀ v : Amb n, |⟪(z : Amb n), v⟫_ℝ| ≤ ‖v‖ := fun v => by
    simpa [h2] using abs_real_inner_le_norm (z : Amb n) v
  set F1 : ℝ → Amb n := fun t => η • ((z : Amb n) - ⟪(z : Amb n), F t⟫_ℝ • F t) with hF1
  set F2 : ℝ → Amb n := fun t =>
    η • -(⟪(z : Amb n), F t⟫_ℝ • F1 t + ⟪(z : Amb n), F1 t⟫_ℝ • F t) with hF2
  set F3 : ℝ → Amb n := fun t =>
    η • -((⟪(z : Amb n), F t⟫_ℝ • F2 t + ⟪(z : Amb n), F1 t⟫_ℝ • F1 t) +
      (⟪(z : Amb n), F1 t⟫_ℝ • F1 t + ⟪(z : Amb n), F2 t⟫_ℝ • F t)) with hF3
  have d0 : ∀ t, HasDerivAt F (F1 t) t := fun t => projectedFlow_deriv η t z q
  have di : ∀ (G : ℝ → Amb n) (G' : Amb n) (t : ℝ), HasDerivAt G G' t →
      HasDerivAt (fun t => ⟪(z : Amb n), G t⟫_ℝ) ⟪(z : Amb n), G'⟫_ℝ t := by
    intro G G' t h
    simpa using (hasDerivAt_const t (z : Amb n)).inner ℝ h
  have d1 : ∀ t, HasDerivAt F1 (F2 t) t := fun t =>
    (((di F _ t (d0 t)).smul (d0 t)).const_sub (z : Amb n)).const_smul η
  have d2 : ∀ t, HasDerivAt F2 (F3 t) t := fun t =>
    ((((di F _ t (d0 t)).smul (d1 t)).add ((di F1 _ t (d1 t)).smul (d0 t))).neg).const_smul η
  have e1 : deriv F = F1 := funext fun t => (d0 t).deriv
  have e2 : deriv F1 = F2 := funext fun t => (d1 t).deriv
  have e3 : deriv F2 = F3 := funext fun t => (d2 t).deriv
  have hsm : ∀ (c : ℝ) (v : Amb n) {a b : ℝ}, |c| ≤ a → ‖v‖ ≤ b → ‖c • v‖ ≤ a * b := by
    intro c v a b ha hb
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hb (norm_nonneg _) ((abs_nonneg _).trans ha)
  have hηs : ∀ (v : Amb n) {b : ℝ}, ‖v‖ ≤ b → ‖η • v‖ ≤ b := by
    intro v b hb
    exact (hsm η v hη hb).trans_eq (one_mul b)
  have b1 : ∀ t, ‖F1 t‖ ≤ 2 := fun t =>
    (flow_vel_le η z q t).trans (by linarith)
  have i0 : ∀ t, |⟪(z : Amb n), F t⟫_ℝ| ≤ 1 := fun t => (hin _).trans (h1 t).le
  have i1 : ∀ t, |⟪(z : Amb n), F1 t⟫_ℝ| ≤ 2 := fun t => (hin _).trans (b1 t)
  have b2 : ∀ t, ‖F2 t‖ ≤ 4 := by
    intro t
    refine hηs _ ?_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have x := hsm _ (F1 t) (i0 t) (b1 t)
    have y := hsm _ (F t) (i1 t) (h1 t).le
    linarith
  have i2 : ∀ t, |⟪(z : Amb n), F2 t⟫_ℝ| ≤ 4 := fun t => (hin _).trans (b2 t)
  have b3 : ∀ t, ‖F3 t‖ ≤ 16 := by
    intro t
    refine hηs _ ?_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have x := (norm_add_le _ _).trans (add_le_add (hsm _ (F2 t) (i0 t) (b2 t))
      (hsm _ (F1 t) (i1 t) (b1 t)))
    have y := (norm_add_le _ _).trans (add_le_add (hsm _ (F1 t) (i1 t) (b1 t))
      (hsm _ (F t) (i2 t) (h1 t).le))
    linarith
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rw [iteratedDeriv_one, e1]
    exact (b1 t).trans (by norm_num)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
    exact (b2 t).trans (by norm_num)
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, e3]
    exact (b3 t).trans (by norm_num)

/-! ### Jets in the coordinates of a finite set of sites -/

/-- The ambient configuration which is `u` on `S` and `w` elsewhere. -/
@[expose] def extendOn (S : Finset (Site R R)) (w : Site R R → Amb n) (u : S → Amb n) :
    Site R R → Amb n := fun x => if h : x ∈ S then u ⟨x, h⟩ else w x

/-- The linear part of `extendOn`. -/
noncomputable def extendLin (S : Finset (Site R R)) :
    (S → Amb n) →L[ℝ] (Site R R → Amb n) :=
  ContinuousLinearMap.pi fun x =>
    if h : x ∈ S then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Amb n) ⟨x, h⟩ else 0

omit [NeZero R] in
theorem extendOn_eq (S : Finset (Site R R)) (w : Site R R → Amb n) (u : S → Amb n) :
    extendOn S w u = extendOn S w 0 + extendLin S u := by
  funext x
  by_cases h : x ∈ S <;> simp [extendOn, extendLin, h]

omit [NeZero R] in
theorem extendLin_eq_sum (S : Finset (Site R R)) (m : S → Amb n) :
    extendLin S m = ∑ s : S, Pi.single (M := fun _ : Site R R => Amb n) s.val (m s) := by
  funext x
  rw [Finset.sum_apply]
  by_cases h : x ∈ S
  · rw [Finset.sum_eq_single_of_mem (⟨x, h⟩ : S) (Finset.mem_univ _)]
    · simp [extendLin, h]
    · intro s _ hs
      exact Pi.single_eq_of_ne (fun e => hs (Subtype.ext e.symm)) _
  · rw [Finset.sum_eq_zero]
    · simp [extendLin, h]
    · intro s _
      exact Pi.single_eq_of_ne (fun (e : x = s.val) => h (e ▸ s.2)) _

variable {τ C c : ℝ} {G : Config (Site R R) n → ℝ}

theorem abs_jet_le (hG : IsRegularEnergy τ C c G) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) {m : ℕ} (hm : 1 ≤ m) (hm4 : m ≤ 4)
    (I : Fin m → Site R R) (v : Fin m → Amb n) : |jet G q I v| ≤ C * ∏ j, ‖v j‖ := by
  by_cases h0 : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := h0
    have h1 : jet G q I v = 0 :=
      ContinuousMultilinearMap.map_coord_zero _ j (by simp [hj])
    rw [h1, abs_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at h0
    set w : Fin m → Amb n := fun j => ‖v j‖⁻¹ • v j with hw
    have hw1 : ∀ j, ‖w j‖ ≤ 1 := fun j => by
      rw [hw]
      simp only [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 j)),
        le_refl]
    have h1 : jet G q I v = (∏ j, ‖v j‖) * jet G q I w := by
      have h2 : (fun j => Pi.single (M := fun _ : Site R R => Amb n) (I j) (v j)) =
          fun j => ‖v j‖ • Pi.single (M := fun _ : Site R R => Amb n) (I j) (w j) := by
        funext j
        rw [← Pi.single_smul, hw]
        simp only [smul_inv_smul₀ (norm_ne_zero_iff.mpr (h0 j))]
      unfold jet
      rw [h2, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    have h3 : |jet G q I w| ≤ C := by
      refine (hG.2.2.1 q hq m hm hm4 I w hw1).trans (mul_le_of_le_one_right hC ?_)
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg _)
    rw [h1, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- The energy in the coordinates of the sites of `S`. -/
@[expose] noncomputable def restricted (G : Config (Site R R) n → ℝ) (S : Finset (Site R R))
    (w : Site R R → Amb n) (u : S → Amb n) : ℝ := normalizedExtension G (extendOn S w u)

theorem isOpen_restricted (S : Finset (Site R R)) (w : Site R R → Amb n) (τ : ℝ) :
    IsOpen {u : S → Amb n | extendOn S w u ∈ ambientChart (chart τ)} := by
  have h := CompactLocalCentres.isOpen_ambientChart (chart (n := n) (R := R) τ)
    (CompactLocalCentres.isOpen_chart τ)
  refine h.preimage ?_
  rw [show (extendOn S w : (S → Amb n) → _) = fun u => extendOn S w 0 + extendLin S u from
    funext (extendOn_eq S w)]
  exact continuous_const.add (extendLin S).continuous

theorem contDiffOn_restricted (hG : IsRegularEnergy τ C c G) (S : Finset (Site R R))
    (w : Site R R → Amb n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (restricted G S w)
      {u | extendOn S w u ∈ ambientChart (chart τ)} := by
  have h : restricted G S w = fun u => normalizedExtension G (extendOn S w 0 + extendLin S u) := by
    funext u
    rw [restricted, extendOn_eq]
  rw [h]
  refine hG.1.comp (contDiff_const.add (extendLin S).contDiff).contDiffOn ?_
  intro u hu
  change extendOn S w 0 + extendLin S u ∈ ambientChart (chart (n := n) (R := R) τ)
  rw [← extendOn_eq]
  exact hu

theorem norm_jet_restricted (hG : IsRegularEnergy τ C c G) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (S : Finset (Site R R)) (w : Site R R → Amb n) (u : S → Amb n)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (hqu : extendOn S w u = fun x => (q x : Amb n))
    {m : ℕ} (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    ‖iteratedFDeriv ℝ m (restricted G S w) u‖ ≤ (S.card : ℝ) ^ m * C := by
  set O := ambientChart (chart (n := n) (R := R) τ) with hO
  have hOo : IsOpen O := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart τ)
  set w0 := extendOn S w 0 with hw0
  set H : (Site R R → Amb n) → ℝ := fun y => normalizedExtension G (w0 + y) with hH
  set s : Set (Site R R → Amb n) := (fun y => w0 + y) ⁻¹' O with hs
  have hso : IsOpen s := hOo.preimage (continuous_const.add continuous_id)
  have hHc : ContDiffOn ℝ (⊤ : ℕ∞) H s :=
    hG.1.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hy => hy
  have hLu : w0 + extendLin S u = fun x => (q x : Amb n) := by rw [hw0, ← extendOn_eq, hqu]
  have hmem : extendLin S u ∈ s := by
    change w0 + extendLin S u ∈ O
    rw [hLu]
    exact CompactLocalCentres.ambientChart_coe _ q hq
  have hg : restricted G S w = H ∘ extendLin S := by
    funext u'
    rw [restricted, extendOn_eq]
    rfl
  have hpre : IsOpen (extendLin (n := n) S ⁻¹' s) := hso.preimage (extendLin S).continuous
  have hD : iteratedFDeriv ℝ m (restricted G S w) u =
      (iteratedFDeriv ℝ m (normalizedExtension G) (fun x => (q x : Amb n))
        ).compContinuousLinearMap fun _ => extendLin S := by
    have h1 := ContinuousLinearMap.iteratedFDerivWithin_comp_right (extendLin (n := n) S) hHc
      hso.uniqueDiffOn hpre.uniqueDiffOn hmem (i := m) (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedFDerivWithin_of_isOpen m hpre hmem, iteratedFDerivWithin_of_isOpen m hso hmem]
      at h1
    rw [hg, h1, hH, iteratedFDeriv_comp_add_left, hLu]
  rw [hD]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hsum : (fun i => extendLin S (v i)) =
      fun i => ∑ s : S, Pi.single (M := fun _ : Site R R => Amb n) s.val (v i s) :=
    funext fun i => extendLin_eq_sum S (v i)
  rw [hsum, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ I : Fin m → S, ‖(iteratedFDeriv ℝ m (normalizedExtension G)
      (fun x => (q x : Amb n))).toMultilinearMap
        (fun i => Pi.single (M := fun _ : Site R R => Amb n) (I i).val (v i (I i)))‖ ≤
      C * ∏ i, ‖v i‖ := by
    intro I
    have h := abs_jet_le hG hC hc hq hm hm4 (fun i => (I i).val) (fun i => v i (I i))
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (v i) (I i)
  refine (Finset.sum_le_sum fun I _ => hterm I).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_assoc]

/-- The derivatives of the energy along a path of the spins in `S`. -/
theorem path_jets (hG : IsRegularEnergy τ C c G) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (S : Finset (Site R R)) (w : Site R R → Amb n) {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → S → Amb n} {N : ℕ} (hN : N ≤ 3) (hγ : ContDiffOn ℝ N γ J)
    (hmem : ∀ t ∈ J, ∃ q : Config (Site R R) n, q ∈ chart τ ∧
      extendOn S w (γ t) = fun x => (q x : Amb n))
    {K : ℝ} (hK : ∀ t ∈ J, ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i γ t‖ ≤ K ^ i) :
    ContDiffOn ℝ N (restricted G S w ∘ γ) J ∧ ∀ t ∈ J, ∀ k, 1 ≤ k → k ≤ N →
      ‖iteratedFDeriv ℝ k (restricted G S w ∘ γ) t‖ ≤
        k.factorial * (((S.card : ℝ) + 1) ^ 3 * C) * K ^ k := by
  set O := {u : S → Amb n | extendOn S w u ∈ ambientChart (chart τ)} with hO
  have hOo : IsOpen O := isOpen_restricted S w τ
  have hg : ContDiffOn ℝ N (restricted G S w) O :=
    (contDiffOn_restricted hG S w).of_le
      (show ((N : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top)
  have hmaps : MapsTo γ J O := by
    intro t ht
    obtain ⟨q, hq, he⟩ := hmem t ht
    change extendOn S w (γ t) ∈ ambientChart (chart (n := n) (R := R) τ)
    rw [he]
    exact CompactLocalCentres.ambientChart_coe _ q hq
  refine ⟨hg.comp hγ hmaps, fun t ht k hk hkN => ?_⟩
  set g' : (S → Amb n) → ℝ := fun u => restricted G S w u - restricted G S w (γ t) with hg'
  have hg'c : ContDiffOn ℝ N g' O := hg.sub contDiffOn_const
  have hcomp : ContDiffOn ℝ N (g' ∘ γ) J := hg'c.comp hγ hmaps
  have hC' : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i g' O (γ t)‖ ≤ ((S.card : ℝ) + 1) ^ 3 * C := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hOo (hmaps ht)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      simp only [hg', sub_self, norm_zero]
      positivity
    · have hat : ContDiffAt ℝ i (restricted G S w) (γ t) :=
        (hg.of_le (by exact_mod_cast hi.trans hkN)).contDiffAt (hOo.mem_nhds (hmaps ht))
      have he : g' = restricted G S w - fun _ => restricted G S w (γ t) := rfl
      rw [he, iteratedFDeriv_sub_apply hat contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
      obtain ⟨q, hq, he⟩ := hmem t ht
      refine (norm_jet_restricted hG hC hc S w (γ t) hq he hi0 (by omega)).trans
        (mul_le_mul_of_nonneg_right ?_ hC)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) i).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega))
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i γ J t‖ ≤ K ^ i := by
    intro i hi hik
    rw [iteratedFDerivWithin_of_isOpen i hJ ht]
    exact hK t ht i hi (hik.trans hkN)
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g') (f := γ) (n := k)
    (N := (N : WithTop ℕ∞)) hg'c hγ (by exact_mod_cast hkN) hOo.uniqueDiffOn hJ.uniqueDiffOn
    hmaps ht hC' hD
  rw [iteratedFDerivWithin_of_isOpen k hJ ht] at h
  have hat : ContDiffAt ℝ k (restricted G S w ∘ γ) t :=
    ((hg.comp hγ hmaps).of_le (by exact_mod_cast hkN)).contDiffAt (hJ.mem_nhds ht)
  have he : g' ∘ γ = (restricted G S w ∘ γ) - fun _ => restricted G S w (γ t) := rfl
  rw [he, iteratedFDeriv_sub_apply hat contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
    Pi.zero_apply, sub_zero] at h
  exact h

/-! ### The dependence on the spins of a finite set -/

/-- A regular energy is Lipschitz in the spins of `S`, with a polynomial constant. -/
theorem energy_lip (hG : IsRegularEnergy τ C c G) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (S : Finset (Site R R)) (x x' : Config (Site R R) n) (hoff : ∀ v ∉ S, x v = x' v)
    {δ : ℝ} (hδ : δ ≤ 1 / 8) (hδτ : 40 * δ ≤ τ)
    (hx : ∀ v, ‖(x v : Amb n) - x' v‖ ≤ 2 * δ) (hx' : x' ∈ chart τ)
    (hch : ∀ e : Bond R, e.1 ∈ S ∨ e.tip ∈ S → chord x' e ≤ τ / 2) :
    |G x - G x'| ≤ 8 * (((S.card : ℝ) + 1) ^ 3 * C) * δ := by
  have hδ0 : 0 ≤ δ := by
    have := (norm_nonneg _).trans (hx 0)
    linarith
  set J : Set ℝ := Ioo (-(1 / 4)) (5 / 4) with hJ
  set u : S → Amb n := fun v => (x v.val : Amb n) - x' v.val with hu
  set w : ℝ → S → Amb n := fun s v => (x' v.val : Amb n) + s • u v with hw
  set γ : ℝ → S → Amb n := fun s v => ‖w s v‖⁻¹ • w s v with hγ
  have hu1 : ∀ v, ‖u v‖ ≤ 2 * δ := fun v => hx v.val
  have hs : ∀ s ∈ J, ∀ v, ‖s • u v‖ ≤ 5 / 2 * δ := by
    intro s hs v
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |s| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
    exact (mul_le_mul h1 (hu1 v) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hw1 : ∀ s ∈ J, ∀ v, |‖w s v‖ - 1| ≤ 5 / 2 * δ := by
    intro s hs' v
    have h1 := abs_norm_sub_norm_le (w s v) (x' v.val : Amb n)
    rw [norm_eq_of_mem_sphere] at h1
    refine h1.trans ?_
    simp only [hw, add_sub_cancel_left]
    exact hs s hs' v
  have hwh : ∀ s ∈ J, ∀ v, 1 / 2 ≤ ‖w s v‖ := fun s hs' v => by
    have := (abs_le.mp (hw1 s hs' v)).1
    linarith
  have hw0 : ∀ s ∈ J, ∀ v, w s v ≠ 0 := fun s hs' v h => by
    have := hwh s hs' v
    rw [h, norm_zero] at this
    linarith
  have hunit : ∀ s ∈ J, ∀ v, ‖γ s v‖ = 1 := fun s hs' v => by
    simp only [hγ, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw0 s hs' v))]
  have hnear : ∀ s ∈ J, ∀ v, ‖γ s v - x' v.val‖ ≤ 5 * δ := by
    intro s hs' v
    have h1 : ‖γ s v - w s v‖ = |‖w s v‖ - 1| := by
      have h0 : ‖w s v‖ ≠ 0 := norm_ne_zero_iff.mpr (hw0 s hs' v)
      have he : γ s v - w s v = (‖w s v‖⁻¹ - 1) • w s v := by
        simp only [hγ, sub_smul, one_smul]
      have h2 : (‖w s v‖⁻¹ - 1) * ‖w s v‖ = 1 - ‖w s v‖ := by
        rw [sub_mul, inv_mul_cancel₀ h0, one_mul]
      calc ‖γ s v - w s v‖ = |‖w s v‖⁻¹ - 1| * |‖w s v‖| := by
            rw [he, norm_smul, Real.norm_eq_abs, abs_norm]
        _ = |‖w s v‖ - 1| := by rw [← abs_mul, h2, abs_sub_comm]
    have h3 : ‖w s v - x' v.val‖ ≤ 5 / 2 * δ := by
      simp only [hw, add_sub_cancel_left]
      exact hs s hs' v
    have h4 := norm_sub_le_norm_sub_add_norm_sub (γ s v) (w s v) (x' v.val : Amb n)
    rw [h1] at h4
    linarith [hw1 s hs' v]
  have hmem : ∀ s ∈ J, ∃ q : Config (Site R R) n, q ∈ chart τ ∧
      extendOn S (fun v => (x' v : Amb n)) (γ s) = fun v => (q v : Amb n) := by
    intro s hs'
    let q : Config (Site R R) n := fun v => if h : v ∈ S then
      ⟨γ s ⟨v, h⟩, by rw [mem_sphere_zero_iff_norm]; exact hunit s hs' _⟩ else x' v
    have hq : ∀ v, (q v : Amb n) = extendOn S (fun v => (x' v : Amb n)) (γ s) v := by
      intro v
      simp only [q, extendOn]
      split <;> rfl
    refine ⟨q, fun e => ?_, funext fun v => (hq v).symm⟩
    have hqn : ∀ v, ‖(q v : Amb n) - x' v‖ ≤ 5 * δ := by
      intro v
      rw [hq]
      unfold extendOn
      split
      · exact hnear s hs' _
      · rw [sub_self, norm_zero]
        linarith
    by_cases he : e.1 ∈ S ∨ e.tip ∈ S
    · have h1 := hch e he
      have h2 : chord q e ≤ chord x' e + 10 * δ := by
        unfold chord
        have he' : (q e.1 : Amb n) - q e.tip = ((q e.1 : Amb n) - x' e.1) +
            ((x' e.1 : Amb n) - x' e.tip) + ((x' e.tip : Amb n) - q e.tip) := by abel
        have h3 := hqn e.tip
        rw [norm_sub_rev] at h3
        rw [he']
        refine (norm_add₃_le).trans ?_
        linarith [hqn e.1]
      have h4 := hx' e
      have h5 : 0 ≤ chord x' e := norm_nonneg _
      linarith
    · push Not at he
      have h1 : q e.1 = x' e.1 := dite_eq_right he.1
      have h2 : q e.tip = x' e.tip := dite_eq_right he.2
      have h3 : chord q e = chord x' e := by simp only [chord, h1, h2]
      rw [h3]
      exact hx' e
  have hwd : ∀ s v, HasDerivAt (fun s => w s v) (u v) s := fun s v =>
    (((hasDerivAt_id s).smul_const (u v)).const_add (x' v.val : Amb n)).congr_deriv
      (one_smul ℝ (u v))
  have hγc : ContDiffOn ℝ (1 : ℕ) γ J := by
    refine contDiffOn_pi.mpr fun v => ?_
    have hwc : ContDiff ℝ (1 : ℕ) fun s : ℝ => w s v := by
      change ContDiff ℝ (1 : ℕ) fun s : ℝ => (x' v.val : Amb n) + s • u v
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    intro s hs'
    have hwa : ContDiffAt ℝ (1 : ℕ) (fun s : ℝ => w s v) s := hwc.contDiffAt
    have hni : ContDiffAt ℝ (1 : ℕ) (fun s : ℝ => ‖w s v‖⁻¹) s :=
      (hwa.norm ℝ (hw0 s hs' v)).inv (norm_ne_zero_iff.mpr (hw0 s hs' v))
    have h : ContDiffAt ℝ (1 : ℕ) (fun s : ℝ => ‖w s v‖⁻¹ • w s v) s := hni.smul hwa
    exact h.contDiffWithinAt
  have hγd : ∀ s ∈ J, ‖deriv γ s‖ ≤ 8 * δ := by
    intro s hs'
    have hd : ∀ v, HasDerivAt (fun s => γ s v)
        (‖w s v‖⁻¹ • u v + (-(⟪w s v, u v⟫_ℝ / ‖w s v‖) / ‖w s v‖ ^ 2) • w s v) s := by
      intro v
      have h0 : ‖w s v‖ ≠ 0 := norm_ne_zero_iff.mpr (hw0 s hs' v)
      have hn : HasDerivAt (fun s => ‖w s v‖) (⟪w s v, u v⟫_ℝ / ‖w s v‖) s := by
        have h1 := ((hwd s v).norm_sq).sqrt (by positivity)
        have h2 : (fun s => Real.sqrt (‖w s v‖ ^ 2)) = fun s => ‖w s v‖ :=
          funext fun s => Real.sqrt_sq (norm_nonneg _)
        rw [h2, Real.sqrt_sq (norm_nonneg _)] at h1
        exact h1.congr_deriv (by ring)
      exact (hn.fun_inv h0).smul (hwd s v)
    rw [(hasDerivAt_pi.mpr hd).deriv]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun v => ?_
    have h0 : 0 < ‖w s v‖ := norm_pos_iff.mpr (hw0 s hs' v)
    have h1 : ‖w s v‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hwh s hs' v)
      norm_num at this ⊢
      exact this
    have h2 : ‖‖w s v‖⁻¹ • u v‖ ≤ 4 * δ := by
      rw [norm_smul, norm_inv, norm_norm]
      exact (mul_le_mul h1 (hu1 v) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h3 : ‖(-(⟪w s v, u v⟫_ℝ / ‖w s v‖) / ‖w s v‖ ^ 2) • w s v‖ ≤ 4 * δ := by
      have h4 := abs_real_inner_le_norm (w s v) (u v)
      have h5 : |⟪w s v, u v⟫_ℝ / ‖w s v‖| ≤ ‖u v‖ := by
        rw [abs_div, abs_norm, div_le_iff₀ h0, mul_comm ‖u v‖]
        exact h4
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_norm]
      have h6 : |⟪w s v, u v⟫_ℝ / ‖w s v‖| / ‖w s v‖ ^ 2 * ‖w s v‖ =
          |⟪w s v, u v⟫_ℝ / ‖w s v‖| * ‖w s v‖⁻¹ := by
        field_simp
      rw [h6]
      exact (mul_le_mul (h5.trans (hu1 v)) h1 (inv_nonneg.mpr h0.le) (by linarith)).trans_eq
        (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hK : ∀ t ∈ J, ∀ i, 1 ≤ i → i ≤ 1 → ‖iteratedFDeriv ℝ i γ t‖ ≤ (8 * δ) ^ i := by
    intro t ht i hi hi1
    obtain rfl : i = 1 := by omega
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, pow_one]
    exact hγd t ht
  obtain ⟨hfc, hfd⟩ := path_jets hG hC hc S (fun v => (x' v : Amb n)) isOpen_Ioo
    (by norm_num : 1 ≤ 3) hγc hmem hK
  set f := restricted G S (fun v => (x' v : Amb n)) ∘ γ with hf
  have hIcc : Icc (0 : ℝ) 1 ⊆ J := fun s hs' =>
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hb : ‖f 1 - f 0‖ ≤ 8 * (((S.card : ℝ) + 1) ^ 3 * C) * δ * ‖(1 : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc 0 1) (fun s hs' => ?_)
      (fun s hs' => ?_) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    · exact (hfc.contDiffAt (isOpen_Ioo.mem_nhds (hIcc hs'))).differentiableAt (by simp)
    · have h := hfd s (hIcc hs') 1 le_rfl le_rfl
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at h
      exact h.trans_eq (by rw [Nat.factorial_one, Nat.cast_one, pow_one]; ring)
  have hend : ∀ (s : ℝ) (y : Config (Site R R) n), (∀ v ∉ S, y v = x' v) →
      (∀ v : S, γ s v = (y v.val : Amb n)) → f s = G y := by
    intro s y h1 h2
    have he : extendOn S (fun v => (x' v : Amb n)) (γ s) = fun v => (y v : Amb n) := by
      funext v
      unfold extendOn
      split
      · exact h2 _
      · rename_i hv
        rw [h1 v hv]
    rw [hf, Function.comp_apply, restricted, he, CompactLocalCentres.normalizedExtension_coe]
  have h1 : f 1 = G x := by
    refine hend 1 x hoff fun v => ?_
    have h2 : w 1 v = (x v.val : Amb n) := by
      simp only [hw, hu, one_smul, add_sub_cancel]
    simp only [hγ, h2, norm_eq_of_mem_sphere, inv_one, one_smul]
  have h0 : f 0 = G x' := by
    refine hend 0 x' (fun _ _ => rfl) fun v => ?_
    have h2 : w 0 v = (x' v.val : Amb n) := by
      simp only [hw, zero_smul, add_zero]
    simp only [hγ, h2, norm_eq_of_mem_sphere, inv_one, one_smul]
  rw [h1, h0] at hb
  simpa using hb

end SigmaModel.CompactTerminalSelectors
