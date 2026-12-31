module

public import SigmaModel.Proofs.Pin.LocalBounds.KernelQuotient
public import SigmaModel.Proofs.Screen.GridRotation.Planes
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean
public import SigmaModel.Proofs.Pin.HistoryWedge.Algebra

/-! Bracket coefficient bound and spatial summation, PinLocalBounds L4502, L4539–L4549. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof Tools ObsTorus Bg
open scoped Matrix

theorem radial_mono {G : Type} [AddCommGroup G] (T : Periods G)
    (x y : G) {k l : ℕ} (hkl : k ≤ l) :
    radial T x y l ≤ radial T x y k := by
  have hd := Tools.dist_nonneg T x y
  unfold radial
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))

theorem radial_triangle {G : Type} [AddCommGroup G] (T : Periods G) (x y z : G) (k : ℕ) :
    radial T x y k * radial T y z k ≤ radial T x z k := by
  have hxy := Tools.dist_nonneg T x y
  have hyz := Tools.dist_nonneg T y z
  have hxz := Tools.dist_nonneg T x z
  have ht := Tools.dist_triangle T x y z
  have h : 1 + T.dist x z ≤ (1+T.dist x y)*(1+T.dist y z) := by
    nlinarith only [ht, mul_nonneg hxy hyz]
  unfold radial
  rw [← mul_pow, ← mul_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h) _

theorem radial_convolution {G : Type} [AddCommGroup G] (T : Periods G) (x y z : G) :
    radial T y z 31 * radial T x y 21 ≤ radial T x z 11 * radial T x y 10 := by
  have h₁ := radial_mono T y z (show 11 ≤ 31 by decide)
  have h₂ : radial T x y 21 = radial T x y 11 * radial T x y 10 := by
    unfold radial
    rw [← pow_add]
  rw [h₂]
  calc
    _ ≤ radial T y z 11 * (radial T x y 11 * radial T x y 10) :=
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (radial_nonneg _ _ _ _) (radial_nonneg _ _ _ _))
    _ = (radial T x y 11 * radial T y z 11) * radial T x y 10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (radial_triangle T x y z 11) (radial_nonneg _ _ _ _)

private theorem generator_bound {G : Type*} {n : ℕ}
    (A : LiftLabel G n → ℝ) (x : G) (K : ℝ) (_hK : 0 ≤ K)
    (hA : ∀ τ, |A (x,τ)| ≤ K) :
    ‖liftGenerator A x‖ ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*K := by
  unfold liftGenerator
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _τ : Bg.RotPlane n, K := by
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (LiftSource.plane_norm_le τ)).trans (hA τ)
    _ = _ := by simp [nsmul_eq_mul]

private theorem comm_bound {G : Type*} {n : ℕ}
    (A B : LiftLabel G n → ℝ) (x : LiftLabel G n) (K N : ℝ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hA : ∀ τ, |A (x.1,τ)| ≤ K) (hB : ∀ τ, |B (x.1,τ)| ≤ N) :
    |pinComm A B x| ≤ 2*((Fintype.card (Bg.RotPlane n) : ℝ)*K)*
      ((Fintype.card (Bg.RotPlane n) : ℝ)*N) := by
  let U := liftGenerator A x.1
  let V := liftGenerator B x.1
  have h₁ := generator_bound A x.1 K hK hA
  have h₂ := generator_bound B x.1 N hN hB
  unfold pinComm liftPlaneCoord
  refine (ScreenGridRotation.spinMatrix_entry_le _ _ _).trans ?_
  change ‖U*V - V*U‖ ≤ _
  calc
    _ ≤ ‖U*V‖ + ‖V*U‖ := norm_sub_le _ _
    _ ≤ ‖U‖*‖V‖ + ‖V‖*‖U‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2*‖U‖*‖V‖ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
      (norm_nonneg _) (by positivity)

open Classical in
private theorem generator_basis {G : Type*} {n : ℕ} (a : LiftLabel G n) (x : G) :
    liftGenerator (pinBasis a) x = if x = a.1 then Bg.planeGenerator a.2 else 0 := by
  classical
  rcases a with ⟨a,τ⟩
  by_cases hx : x = a
  · subst x
    simp only [liftGenerator, pinBasis, Pi.single_apply, Prod.mk.injEq, true_and, ite_smul,
      one_smul, ite_true]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro b _ hb
      rw [ite_eq_right hb]
      exact zero_smul ℝ (Bg.planeGenerator b)
    · simp
  · simp only [liftGenerator, pinBasis, Pi.single_apply, Prod.mk.injEq, hx, false_and, ite_false]
    apply Finset.sum_eq_zero
    intro b _
    exact zero_smul ℝ (Bg.planeGenerator b)

private theorem comm_basis_zero {G : Type*} {n : ℕ} (a b c : LiftLabel G n)
    (h : c.1 ≠ a.1 ∨ c.1 ≠ b.1) :
    pinComm (pinBasis a) (pinBasis b) c = 0 := by
  classical
  unfold pinComm
  rw [generator_basis, generator_basis]
  rcases h with h | h <;> simp [h, liftPlaneCoord, spinMatrix]

private theorem comm_basis_bound {G : Type*} {n : ℕ} (a b c : LiftLabel G n) :
    |pinComm (pinBasis a) (pinBasis b) c| ≤ 2 := by
  classical
  unfold pinComm liftPlaneCoord
  refine (ScreenGridRotation.spinMatrix_entry_le _ _ _).trans ?_
  rw [generator_basis, generator_basis]
  have h₁ : ‖if c.1 = a.1 then Bg.planeGenerator a.2 else 0‖ ≤ 1 := by
    split
    · exact LiftSource.plane_norm_le _
    · simp
  have h₂ : ‖if c.1 = b.1 then Bg.planeGenerator b.2 else 0‖ ≤ 1 := by
    split
    · exact LiftSource.plane_norm_le _
    · simp
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  nlinarith [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]

section Actual

open LiftOneSmoothProof PinHistoryWedge

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

theorem fine_radial_mass (M : ℝ) (o : X.Grp (i+1))
    (hm : ∑ y, radial H.U o y 10 ≤ M) :
    ∑ a : LiftLabel (X.Grp i) n, radial H.U o (H.T.blockOf D.grid H.U a.1) 10 ≤
      (Fintype.card (Bg.RotPlane n) : ℝ)*(L:ℝ)^2*M := by
  classical
  let e := ObsEnergy.blockSiteEquiv H.lawful H.period.1
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← e.sum_comp]
  have he (p : X.Grp (i+1) × D.grid.block) :
      H.T.blockOf D.grid H.U (e p) = p.1 := by
    rw [show e p = H.T.siteOf D.grid H.U p.1 p.2 from
      ObsEnergy.blockSiteEquiv_apply H.lawful H.period.1 p]
    exact LiftFlatScore.blockOf_siteOf H.lawful H.T H.U H.period.1 p.1 p.2.property
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
  have hc : D.grid.block.card = L^2 := by
    rw [H.grid]
    exact DriftSchur.ordinaryBlock_card (H.grid ▸ H.lawful)
  rw [hc, Nat.cast_pow, ← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

private theorem partial_input_deriv (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (a : LiftLabel (X.Grp i) n) :
    liftBasisDeriv a (fun r => D.kernel X i r V x b) q =
      kernelDeriv D X i q V x b (Sum.inl a.1,a.2) := by
  classical
  unfold kernelDeriv
  apply LiftGluingTools.basisDeriv_congr _ _ _ _ _ _ 0
  filter_upwards [] with t
  let γ := LocScore.siteCurve (Sum.inl a.1 : Sites X i) (Bg.planeGenerator a.2)
    (Sum.elim q V) t
  have hq : γ ∘ Sum.inl = LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t := by
    funext y
    apply Subtype.ext
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    change (γ (Sum.inl y) : Amb n) = _
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    simp
  have hV : γ ∘ Sum.inr = V := by
    funext y
    apply Subtype.ext
    change (γ (Sum.inr y) : Amb n) = _
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    simp
  change _ = D.kernel X i (γ ∘ Sum.inl) (γ ∘ Sum.inr) x b + 0
  rw [hq, hV, add_zero]

private theorem partial_output_deriv (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b a : LiftLabel (X.Grp (i+1)) n) :
    liftBasisDeriv a (fun r => D.kernel X i q r x b) V =
      kernelDeriv D X i q V x b (Sum.inr a.1,a.2) := by
  classical
  unfold kernelDeriv
  apply LiftGluingTools.basisDeriv_congr _ _ _ _ _ _ 0
  filter_upwards [] with t
  let γ := LocScore.siteCurve (Sum.inr a.1 : Sites X i) (Bg.planeGenerator a.2)
    (Sum.elim q V) t
  have hq : γ ∘ Sum.inl = q := by
    funext y
    apply Subtype.ext
    change (γ (Sum.inl y) : Amb n) = _
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    simp
  have hV : γ ∘ Sum.inr = LocScore.siteCurve a.1 (Bg.planeGenerator a.2) V t := by
    funext y
    apply Subtype.ext
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    change (γ (Sum.inr y) : Amb n) = _
    rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew a.2)]
    simp
  change _ = D.kernel X i (γ ∘ Sum.inl) (γ ∘ Sum.inr) x b + 0
  rw [hq,hV,add_zero]

private theorem along_basis (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n) :
    liftAlong (D.kernel X i) (pinBasis a)
        (fun r W => (D.kernel X i r W *ᵥ pinBasis b) x) q V =
      (∑ t, D.kernel X i q V t a * kernelDeriv D X i q V x b (Sum.inl t.1,t.2)) +
        kernelDeriv D X i q V x b (Sum.inr a.1,a.2) := by
  classical
  unfold liftAlong
  simp_rw [mulVec_basis, partial_input_deriv, partial_output_deriv, basis_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem output_comm_bound (A : ℝ) (hA : 0 ≤ A)
    {B : ℝ} (h : KernelBounds H A B)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n) :
    |(D.kernel X i q V *ᵥ pinComm (pinBasis a) (pinBasis b)) x| ≤
      2*(Fintype.card (Bg.RotPlane n) : ℝ)*A *
        radial H.U (H.T.blockOf D.grid H.U x.1) a.1 11 *
        radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 := by
  classical
  let o := H.T.blockOf D.grid H.U x.1
  let U := D.kernel X i q V
  have hpos (y : X.Grp (i+1)) : 0 ≤ radial H.U o y 11 := radial_nonneg _ _ _ _
  by_cases hab : a.1 = b.1
  · have hrad : radial H.U o a.1 31 ≤ radial H.U o a.1 11*radial H.U o b.1 11 := by
      rw [← hab]
      exact (radial_mono H.U o a.1 (show 22 ≤ 31 by decide)).trans_eq (by
        unfold radial; rw [← pow_add])
    unfold Matrix.mulVec dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a.1]
    · calc
        _ ≤ ∑ _τ : Bg.RotPlane n, 2*A*radial H.U o a.1 11*radial H.U o b.1 11 := by
          refine Finset.sum_le_sum fun τ _ => ?_
          rw [abs_mul]
          have hp := (h.value q V x (a.1,τ)).trans (mul_le_mul_of_nonneg_left hrad hA)
          exact (mul_le_mul hp (comm_basis_bound a b (a.1,τ)) (abs_nonneg _)
            (mul_nonneg hA (mul_nonneg (hpos _) (hpos _)))).trans_eq (by ring)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro τ _
      rw [comm_basis_zero a b (y,τ) (Or.inl hy), mul_zero, abs_zero]
    · simp
  · have hzero : pinComm (pinBasis a) (pinBasis b) = 0 := by
      funext y
      apply comm_basis_zero
      by_cases h : y.1 = a.1
      · exact Or.inr (fun he => hab (h.symm.trans he))
      · exact Or.inl h
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) (hpos _)) (hpos _)

private theorem input_comm_bound (A : ℝ) (hA : 0 ≤ A)
    {B : ℝ} (h : KernelBounds H A B)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n) :
    |pinComm (D.kernel X i q V *ᵥ pinBasis a)
        (D.kernel X i q V *ᵥ pinBasis b) x| ≤
      2*((Fintype.card (Bg.RotPlane n) : ℝ)*A)^2 *
        radial H.U (H.T.blockOf D.grid H.U x.1) a.1 11 *
        radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 := by
  let o := H.T.blockOf D.grid H.U x.1
  let K := A*radial H.U o a.1 11
  let N := A*radial H.U o b.1 11
  have hK : 0 ≤ K := mul_nonneg hA (radial_nonneg _ _ _ _)
  have hN : 0 ≤ N := mul_nonneg hA (radial_nonneg _ _ _ _)
  have hp (c : LiftLabel (X.Grp (i+1)) n) τ :
      |(D.kernel X i q V *ᵥ pinBasis c) (x.1,τ)| ≤ A*radial H.U o c.1 11 := by
    rw [mulVec_basis]
    exact (h.value q V (x.1,τ) c).trans
      (mul_le_mul_of_nonneg_left (radial_mono _ _ _ (by decide)) hA)
  refine (comm_bound _ _ x K N hK hN (hp a) (hp b)).trans_eq ?_
  dsimp only [K,N,o]
  ring

private theorem along_bound (A B M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : KernelBounds H A B)
    (hm : ∀ o, ∑ y, radial H.U o y 10 ≤ M)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x.1 (H.s^25)) q V) :
    |liftAlong (D.kernel X i) (pinBasis a)
        (fun r W => (D.kernel X i r W *ᵥ pinBasis b) x) q V| ≤
      (A*B*((Fintype.card (Bg.RotPlane n) : ℝ)*(L:ℝ)^2*M) + B) *
        radial H.U (H.T.blockOf D.grid H.U x.1) a.1 11 *
        radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 := by
  rw [along_basis]
  let o := H.T.blockOf D.grid H.U x.1
  let wa := radial H.U o a.1 11
  let wb := radial H.U o b.1 11
  have hwa : 0 ≤ wa := radial_nonneg _ _ _ _
  have hwb : 0 ≤ wb := radial_nonneg _ _ _ _
  have hsum (t : LiftLabel (X.Grp i) n) :
      |D.kernel X i q V t a * kernelDeriv D X i q V x b (Sum.inl t.1,t.2)| ≤
        (A*B*wa*wb)*radial H.U o (H.T.blockOf D.grid H.U t.1) 10 := by
    let p := H.T.blockOf D.grid H.U t.1
    have h₁ := h.value q V t a
    have h₂ := h.deriv q V x b (Sum.inl t.1,t.2) hg
    have h₂' : |kernelDeriv D X i q V x b (Sum.inl t.1,t.2)| ≤
        B*wb*radial H.U o p 21 := h₂.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (radial_mono _ _ _ (by decide)) hB)
          (radial_nonneg _ _ _ _))
    rw [abs_mul]
    calc
      _ ≤ (A*radial H.U p a.1 31)*(B*wb*radial H.U o p 21) :=
        mul_le_mul h₁ h₂' (abs_nonneg _) (mul_nonneg hA (radial_nonneg _ _ _ _))
      _ = (A*B*wb)*(radial H.U p a.1 31*radial H.U o p 21) := by ring
      _ ≤ (A*B*wb)*(wa*radial H.U o p 10) :=
        mul_le_mul_of_nonneg_left (radial_convolution H.U o p a.1) (by positivity)
      _ = _ := by ring
  have hd := h.deriv q V x b (Sum.inr a.1,a.2) hg
  have hd' : |kernelDeriv D X i q V x b (Sum.inr a.1,a.2)| ≤ B*wa*wb := by
    refine hd.trans ?_
    have h₁ := radial_mono H.U o b.1 (show 11 ≤ 21 by decide)
    have h₂ := radial_mono H.U o a.1 (show 11 ≤ 21 by decide)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hB) h₂
      (radial_nonneg _ _ _ _) (mul_nonneg hB hwb)).trans_eq (by ring)
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (∑ t, |D.kernel X i q V t a * kernelDeriv D X i q V x b (Sum.inl t.1,t.2)|) +
        B*wa*wb := add_le_add (Finset.abs_sum_le_sum_abs _ _) hd'
    _ ≤ (∑ t : LiftLabel (X.Grp i) n,
        (A*B*wa*wb)*radial H.U o (H.T.blockOf D.grid H.U t.1) 10) + B*wa*wb :=
      add_le_add_left (Finset.sum_le_sum fun t _ => hsum t) _
    _ ≤ (A*B*wa*wb)*((Fintype.card (Bg.RotPlane n) : ℝ)*(L:ℝ)^2*M) + B*wa*wb := by
      rw [← Finset.mul_sum]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (fine_radial_mass H M o (hm o))
        (by positivity)) _
    _ = _ := by ring

noncomputable def bracketBudget (n L : ℕ) (A B M : ℝ) : ℝ :=
  2*(Fintype.card (Bg.RotPlane n) : ℝ)*A + 2*((Fintype.card (Bg.RotPlane n) : ℝ)*A)^2 +
    2*(A*B*((Fintype.card (Bg.RotPlane n) : ℝ)*(L:ℝ)^2*M) + B)

/-- The bracket coefficient is bounded uniformly by the two source profiles. -/
theorem bracket_coefficient (A B M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : KernelBounds H A B) (hm : ∀ o, ∑ y, radial H.U o y 10 ≤ M)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i+1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x.1 (H.s^25)) q V) :
    |pinSource (D.kernel X i) q V (.inr (a,b)) x| ≤ bracketBudget n L A B M *
      radial H.U (H.T.blockOf D.grid H.U x.1) a.1 11 *
      radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 := by
  have h₁ := output_comm_bound H A hA h q V x a b
  have h₂ := input_comm_bound H A hA h q V x a b
  have h₃ := along_bound H A B M hA hB h hm q V x a b hg
  have h₄ := along_bound H A B M hA hB h hm q V x b a hg
  unfold pinSource pinBracket bracketBudget
  have hs (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b
  refine (hs _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (hs _ _) _) _).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

end Actual

end SigmaModel.PinLocalBoundsAux
