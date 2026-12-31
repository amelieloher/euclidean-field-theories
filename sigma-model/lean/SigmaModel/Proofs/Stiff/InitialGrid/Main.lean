module

public import SigmaModel.Statements.Stiff.Reference
import SigmaModel.Proofs.Stiff.InitialGrid.Regular
import SigmaModel.Proofs.Stiff.InitialGrid.Bounds
import SigmaModel.Proofs.Stiff.InitialGrid.ChartJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# CompactInitialGrid (u.clk.initial)

The initial step of the clock: the pair of history energies on a square torus and on a torus of at
least four times its side satisfies the hypotheses of the incoming step
(P2:L2817, L2895, L2993). The quadratic part of each energy is the folded Laplacian plus the scalar
Hessian of the logarithm of the weight; the plane reference is the shortest lift of the latter on
the larger torus, and the two are compared by the increment matching of the weights.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff Filter
open scoped ENNReal Matrix

namespace SigmaModel.CompactInitialGrid

/-- The exponential smallness of the weights beats every fixed constant and power. -/
private theorem eventually_small (c K ε : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, K * Real.exp (-c * b) ≤ ε * b ^ (-(5 / 2 : ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2) c hc).eventually_le_const
    (u := ε / (K + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 0] with b hb h0
  have hr : 0 < b ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ hr]
  have h1 := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ K + 1)
  rw [mul_div_cancel₀ _ (by positivity : K + 1 ≠ 0)] at h1
  have h2 : 0 ≤ b ^ (5 / 2 : ℝ) * Real.exp (-c * b) := by positivity
  nlinarith

/-- The exponential smallness of the weights beats every fixed positive constant. -/
private theorem eventually_small_const (c C Γ ε : ℝ) (hc : 0 < c) (hK : 0 ≤ C * Γ) (hε : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, C * Real.exp (-c * b) * Γ ≤ ε := by
  filter_upwards [eventually_small c (C * Γ) ε hc hK hε, eventually_ge_atTop 1] with b hb h1
  rw [mul_right_comm]
  exact hb.trans (mul_le_of_le_one_right hε.le
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)))

/-- The initial energy is the unit energy minus the logarithm of the weight over `b`. -/
private theorem initialEnergy_eq {S n : ℕ} [NeZero S] {b : ℝ} (hb : b ≠ 0)
    (Z : Config (Site S S) n → ℝ) :
    initialEnergy b Z = fun q => torusEnergy 1 q + (-b⁻¹) * Real.log (Z q) := by
  funext q
  unfold initialEnergy
  rw [sub_div, torusEnergy_div b hb]
  ring

/-- The initial energy inherits the symmetries of the weight. -/
private theorem energy_symmetry {S n : ℕ} [NeZero S] {τ b : ℝ} (hb : b ≠ 0)
    {Z : Config (Site S S) n → ℝ} (hsym : ReferenceSymmetry τ Z) :
    ReferenceSymmetry τ (initialEnergy b Z) := by
  rw [initialEnergy_eq hb]
  have hs := torusEnergy_symmetry (R := S) (n := n) τ
  refine ⟨fun a q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have e := hs.1 a q hq
    dsimp only at e ⊢
    rw [e, hsym.1 a q hq]
  · have e := hs.2.1 q hq
    dsimp only at e ⊢
    rw [e, hsym.2.1 q hq]
  · have e := hs.2.2 q hq
    dsimp only at e ⊢
    rw [e, hsym.2.2 q hq]

/-- The scalar Hessian of a symmetric weight is invariant under the lattice symmetries. -/
private theorem hessian_symmetry {S n : ℕ} [NeZero S] (hn : 2 ≤ n) {τ δ v : ℝ} (hτ : 0 < τ)
    {Z : Config (Site S S) n → ℝ} {H : Matrix (Site S S) (Site S S) ℝ}
    (hH : Hess τ δ v (fun q => Real.log (Z q)) H) (hsym : ReferenceSymmetry τ Z) :
    (∀ x y z, H (x + z) (y + z) = H x y) ∧ (∀ x y, H (-x.1, x.2) (-y.1, y.2) = H x y) ∧
      ∀ x y, H (x.2, x.1) (y.2, y.1) = H x y := by
  have h (σ : Site S S ≃ Site S S)
      (hσ : ∀ q ∈ chart (R := S) (n := n) τ, Z (fun z => q (σ z)) = Z q)
      (x y : Site S S) : H (σ x) (σ y) = H x y :=
    scalarHessian_equivariant hn hτ hH.inv.smooth hH.scalar σ
      (fun q hq => congrArg Real.log (hσ q hq)) x y
  exact ⟨fun x y z => h (Equiv.addRight z) (hsym.1 z) x y,
    h ((Equiv.neg (ZMod S)).prodCongr (Equiv.refl (ZMod S))) hsym.2.1,
    h (Equiv.prodComm (ZMod S) (ZMod S)) hsym.2.2⟩

/-- The plane reference built from a small symmetric correction satisfies the reference bound. -/
private theorem reference_bound {S : ℕ} [NeZero S] (hS : 3 ≤ S) {F : FormClass}
    (hF : IsForm F laplaceForm) {h CL b : ℝ} (D : Matrix (Site S S) (Site S S) ℝ)
    (href : ∀ x y, D (-x.1, x.2) (-y.1, y.2) = D x y)
    (hsw : ∀ x y, D (x.2, x.1) (y.2, y.1) = D x y) (hrow : ∀ x, ∑ y, D x y = 0)
    (hstrip : driftStripNorm (row D) h ≤ ENNReal.ofReal (CL / b)) :
    ReferenceBound F h CL b (laplaceForm + row D) laplaceForm := by
  have hsummable (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
      Summable (fun x => |f x| * Real.exp (h * stepNorm x)) := by
    refine summable_of_hasFiniteSupport (hf.subset fun z hz => ?_)
    intro h0
    exact hz (by simp [h0])
  have hsupp : (Function.support (laplaceForm + row D)).Finite :=
    (laplaceForm_support.union (row_support hS D)).subset (Function.support_add _ _)
  refine ⟨hF, hsummable _ laplaceForm_support, hsummable _ hsupp, ?_, fun x => ?_, ?_⟩
  · have := (laplaceForm_hasSum.add (row_hasSum hS D hrow)).tsum_eq
    rwa [add_zero] at this
  · have h1 := laplaceForm_symmetries x
    have h2 := row_symmetries hS D href hsw x
    simp only [Pi.add_apply, h1.1, h1.2, h2.1, h2.2, and_self]
  · rwa [add_sub_cancel_left]

end SigmaModel.CompactInitialGrid

namespace SigmaModel

open CompactInitialGrid

/-- The initial step of the clock (u.clk.initial; P2:L2817, L2895, L2993). -/
theorem CompactInitialGrid.proof : CompactInitialGrid.Stmt := by
  intro d hd F hF v h cK csp η α hv hh hhv hcK hcKh hcsp hcspK hη hηv hα hαm A E hA hE L hL
    τ C c M' p CL hτ hC hc hM' hp hCL M hM s₀ hs₀
  have hαv : α ≤ v / 16 := by
    have := hαm.trans_le (min_le_left _ _)
    linarith only [this, hcKh, hhv, hv]
  have hcKv : cK ≤ v / 16 := by linarith only [hcKh, hhv]
  obtain ⟨Q, hQ, hreg⟩ := step_regular (d + 1) (by omega) hv
  obtain ⟨Γ4, hΓ4, h4⟩ := poleJet_bound d 4 (by norm_num)
  obtain ⟨Γ6, hΓ6, h6⟩ := poleJet_bound d 6 (by norm_num)
  obtain ⟨Γh, hΓh, hcmp⟩ := strip_bound (n := d + 1) (A := A) (E := E)
    hτ hv hαv hcKv hA.le L (by omega)
  have hS1 := stepSum_nonneg (v - h)
  -- the single smallness condition
  let K0 := C + 2 * (1 + Q) * C + C * stepSum (v - h) + Γ4 * C + Γ6 * C
  let Mmin := min (M 4) (min (M 5) (min (M 6) (min (M 7) (M 8))))
  have hMmin : 0 < Mmin := by
    simp only [Mmin, lt_min_iff]
    exact ⟨hM 4, hM 5, hM 6, hM 7, hM 8⟩
  let ε := min 1 (min Mmin (min M' CL))
  have hε : 0 < ε := lt_min one_pos (lt_min hMmin (lt_min hM' hCL))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε ≤ Mmin := (min_le_right _ _).trans (min_le_left _ _)
  have hεM' : ε ≤ M' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεCL : ε ≤ CL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmallE : ∀ᶠ b : ℝ in atTop, 1 ≤ b ∧ K0 * Real.exp (-c * b) ≤ ε * b ^ (-(5 / 2 : ℝ)) :=
    (eventually_ge_atTop 1).and (eventually_small c K0 ε hc (by positivity) hε)
  have hAE : 0 < A * E / L := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hstripE := eventually_small_const c C Γh (A * E / L) hc (by positivity) hAE
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hsmallE.and hstripE)
  refine ⟨max 1 b₀, le_max_left _ _, ?_⟩
  intro b hb R R' _ _ hR hRR Za Zr hZa hZr hsym iaa irr iar
  obtain ⟨⟨hb1, hsmall⟩, hsmallstrip⟩ := hb₀ b ((le_max_right _ _).trans hb)
  have hb0 : 0 < b := by linarith
  have hR' : 3 ≤ R' := by omega
  have hn : 3 ≤ d + 1 := by omega
  set δ := C * Real.exp (-c * b) with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hpow : b ^ (-(5 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
  have hpow0 : 0 ≤ b ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hb0.le _
  have use (X : ℝ) (hX : X * C ≤ K0) : X * δ ≤ ε * b ^ (-(5 / 2 : ℝ)) := by
    rw [hδdef, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _)).trans hsmall
  have use1 (X : ℝ) (hX : X * C ≤ K0) : X * δ ≤ ε :=
    (use X hX).trans (mul_le_of_le_one_right hε.le hpow)
  have t1 : 0 ≤ 2 * (1 + Q) * C := by positivity
  have t2 : 0 ≤ C * stepSum (v - h) := mul_nonneg hC.le hS1
  have t3 : 0 ≤ Γ4 * C := by positivity
  have t4 : 0 ≤ Γ6 * C := by positivity
  have hδ1 : δ ≤ 1 := by
    have := use1 1 (by simp only [K0]; linarith)
    rw [one_mul] at this
    exact this.trans hε1
  have hQδ : 2 * (1 + Q) * δ ≤ ε := use1 _ (by simp only [K0]; linarith [hC])
  -- the two history weights and their Hessians
  let Fa := fun q => Real.log (Za q)
  let Fr := fun q => Real.log (Zr q)
  have ia : Invariant τ Fa := log_invariant hZa
  have ir : Invariant τ Fr := log_invariant hZr
  have ja (q : Config (Site R R) (d + 1)) (hq : q ∈ chart τ) (m : ℕ) (hm : 1 ≤ m)
      (hm' : m ≤ 8) (I : Fin m → Site R R) (w : Fin m → Amb (d + 1)) (hw : ∀ j, ‖w j‖ ≤ 1) :=
    log_jets hZa hq hm hm' I w hw
  have jr (q : Config (Site R' R') (d + 1)) (hq : q ∈ chart τ) (m : ℕ) (hm : 1 ≤ m)
      (hm' : m ≤ 8) (I : Fin m → Site R' R') (w : Fin m → Amb (d + 1)) (hw : ∀ j, ‖w j‖ ≤ 1) :=
    log_jets hZr hq hm hm' I w hw
  have flat (t : ℕ) : δ * Real.exp (-v * t) ≤ δ :=
    mul_le_of_le_one_right hδ (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
  obtain ⟨Ha, ha⟩ := exists_hess hR hn hτ ia (δ := δ) (v := v)
    fun q hq I w hw => (ja q hq 2 (by norm_num) (by norm_num) I w hw).1
  obtain ⟨Hr, hr⟩ := exists_hess hR' hn hτ ir (δ := δ) (v := v)
    fun q hq I w hw => (jr q hq 2 (by norm_num) (by norm_num) I w hw).1
  let Kr := (-b⁻¹) • Hr
  have habs (z : ℝ) : |(-b⁻¹) * z| ≤ |z| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hb0.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb1)
  have hKr (x y : Site R' R') : |Kr x y| ≤ δ * Real.exp (-v * siteDist x y) :=
    (habs _).trans (hr.entry x y)
  -- the symmetries of the reference correction
  obtain ⟨htrH, hrefH, hswH⟩ := hessian_symmetry (by omega) hτ hr hsym
  have htr (x y z : Site R' R') : Kr (x + z) (y + z) = Kr x y :=
    congrArg (fun t => -b⁻¹ * t) (htrH x y z)
  have href (x y : Site R' R') : Kr (-x.1, x.2) (-y.1, y.2) = Kr x y :=
    congrArg (fun t => -b⁻¹ * t) (hrefH x y)
  have hsw (x y : Site R' R') : Kr (x.2, x.1) (y.2, y.1) = Kr x y :=
    congrArg (fun t => -b⁻¹ * t) (hswH x y)
  have hrow (x : Site R' R') : ∑ y, Kr x y = 0 := by
    simp only [Kr, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hr.row, mul_zero]
  have hregular {S : ℕ} [NeZero S] (hS : 3 ≤ S) {Z : Config (Site S S) (d + 1) → ℝ}
      (hZ : InitialHistoryBound τ b C c v Z) {H : Matrix (Site S S) (Site S S) ℝ}
      (hH : Hess τ δ v (fun q => Real.log (Z q)) H) :
      StepRegular τ csp b M M' p (initialEnergy b Z) (lap S + (-b⁻¹) • H) := by
    rw [initialEnergy_eq hb0.ne']
    refine hreg S hS τ b δ csp p M' M hτ hb1 hp (by linarith) hδ (fun m hm hm' => ?_)
      (hQδ.trans hεM') (hQδ.trans hε1) _ H hH
      (fun q hq m hm hm' I w hw => log_jets hZ hq hm hm' I w hw)
    refine hQδ.trans (hεM.trans ?_)
    interval_cases m <;> simp [Mmin]
  have hstrip : driftStripNorm (row Kr) h ≤ ENNReal.ofReal (stepSum (v - h) * δ) := by
    rw [mul_comm]
    exact row_strip hδ (by linarith) Kr hR' hKr
  have hsmallS : stepSum (v - h) * δ ≤ ε * b ^ (-(5 / 2 : ℝ)) :=
    use _ (by simp only [K0]; linarith [hC])
  have hsmallCL : stepSum (v - h) * δ ≤ CL / b := by
    have h1 : b ^ (-(5 / 2 : ℝ)) ≤ b⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
    rw [div_eq_mul_inv]
    exact hsmallS.trans (mul_le_mul hεCL h1 hpow0 hCL.le)
  refine ⟨lap R + (-b⁻¹) • Ha, lap R' + Kr, ?_⟩
  intro κ
  have hκ : κ = laplaceForm + row Kr := referenceLift_eq Kr
  have hsub : κ - laplaceForm = row Kr := by rw [hκ, add_sub_cancel_left]
  refine ⟨hregular hR hZa ha, hregular hR' hZr hr, energy_symmetry hb0.ne' hsym,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the reference bound
    rw [hκ]
    exact reference_bound hR' hF Kr href hsw hrow
      (hstrip.trans (ENNReal.ofReal_le_ofReal hsmallCL))
  · rw [hκ, planeFold_row hR' Kr htr]
  · rw [hsub]
    exact hstrip.trans (ENNReal.ofReal_le_ofReal
      (hsmallS.trans (mul_le_of_le_one_left hpow0 hε1)))
  · -- the pole tensors
    intro m hm
    have bound (Γ : ℝ) (hΓ : 0 ≤ Γ) (hΓK : Γ * C ≤ K0)
        (hpj : ∀ (I : Fin m → Site R' R') (w : Fin m → Amb d), (∀ j, ‖w j‖ ≤ 1) →
          |poleJet (m := m) Fr I w| ≤ Γ * δ * Real.exp (-v * diameter I)) :=
      pole_norm (h := h) hτ hb1 hh.le (by linarith) ir.smooth hm (mul_nonneg hΓ hδ)
        ((use Γ hΓK).trans (mul_le_of_le_one_left hpow0 hε1)) hpj
    rw [initialEnergy_eq hb0.ne']
    rcases hm with rfl | rfl
    · exact bound Γ4 hΓ4.le (by simp only [K0]; linarith [hC]) fun I w hw =>
        h4 R' τ Fr hτ ir.smooth δ v hδ
          (fun q hq k hk hk' J z hz => (jr q hq k hk (by omega) J z hz).1) I w hw
    · exact bound Γ6 hΓ6.le (by simp only [K0]; linarith [hC]) fun I w hw =>
        h6 R' τ Fr hτ ir.smooth δ v hδ
          (fun q hq k hk hk' J z hz => (jr q hq k hk (by omega) J z hz).1) I w hw
  · rw [initialEnergy_eq hb0.ne']
    exact energy_increment hR hR hb1 hδ1 (by linarith) hs₀ iaa
  · rw [initialEnergy_eq hb0.ne']
    exact energy_increment hR' hR' hb1 hδ1 (by linarith) hs₀ irr
  · rw [initialEnergy_eq hb0.ne', initialEnergy_eq hb0.ne']
    exact energy_increment hR hR' hb1 hδ1 (by linarith) hs₀ iar
  · -- the strip bound
    rw [hκ]
    exact hcmp b hb1 R R' hR hRR δ Fa Fr Ha Hr hδ ha hr
      (fun q hq I w hw => (ja q hq 3 (by norm_num) (by norm_num) I w hw).1.trans (flat _))
      (fun q hq I w hw => (jr q hq 3 (by norm_num) (by norm_num) I w hw).1.trans (flat _))
      iar htrH hsmallstrip

end SigmaModel
