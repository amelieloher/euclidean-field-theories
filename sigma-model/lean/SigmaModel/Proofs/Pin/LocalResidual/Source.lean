module

public import SigmaModel.Proofs.Pin.LocalResidual.Algebra
public import SigmaModel.Proofs.Pin.LocalResidual.Support
public import SigmaModel.Proofs.Lift.ErrorApprox.Column

/-! Range and polynomial bounds for the physical sources of L4555 and L4563. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg Tools LiftGrowth

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The coefficient range and jets of the one-observation lift needed by the
pointwise estimates. -/
structure SourceData (D : LiftStepData n L) (X : TorusChain) (i : ℕ) (M : ℝ) : Prop where
  M_one : 1 ≤ M
  range : ∀ x a, Real.log D.strength ^ 18 < X.liftParentDist D.grid i x.1 a.1 →
    ∀ q V, D.kernel X i q V x a = 0
  dependence : ∀ x a q q' V V',
    Set.EqOn q q' {z | (X.per i).dist x.1 z ≤ Real.log D.strength ^ 18} →
    Set.EqOn V V' {z | X.liftParentDist D.grid i x.1 z ≤ Real.log D.strength ^ 18} →
    D.kernel X i q V x a = D.kernel X i q' V' x a
  value : ∀ x a q V, |D.kernel X i q V x a| ≤ M
  inputDeriv : ∀ x a j q V,
    |liftBasisDeriv j (fun r => D.kernel X i r V x a) q| ≤ M
  outputDeriv : ∀ x a j q V,
    |liftBasisDeriv j (fun W => D.kernel X i q W x a) V| ≤ M

variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ} {M : ℝ}

open Classical in
private theorem kernel_input_zero (h : SourceData D X i M)
    (x : LiftLabel (X.Grp i) n) (a : LiftLabel (X.Grp (i+1)) n) (j : LiftLabel (X.Grp i) n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (hj : Real.log D.strength ^ 18 < (X.per i).dist x.1 j.1) :
    liftBasisDeriv j (fun r => D.kernel X i r V x a) q = 0 := by
  apply basisDeriv_of_site_const
  intro u
  apply h.dependence
  · intro y hy
    rw [Function.update_of_ne]
    intro he
    subst y
    exact (not_lt_of_ge hy) hj
  · exact Set.eqOn_refl _ _

open Classical in
private theorem kernel_output_zero (h : SourceData D X i M)
    (x : LiftLabel (X.Grp i) n) (a j : LiftLabel (X.Grp (i+1)) n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (hj : Real.log D.strength ^ 18 < X.liftParentDist D.grid i x.1 j.1) :
    liftBasisDeriv j (fun W => D.kernel X i q W x a) V = 0 := by
  apply basisDeriv_of_site_const
  intro u
  apply h.dependence
  · exact Set.eqOn_refl _ _
  · intro y hy
    rw [Function.update_of_ne]
    intro he
    subst y
    exact (not_lt_of_ge hy) hj

private theorem along_basis (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a b : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n) :
    liftAlong (D.kernel X i) (pinBasis a)
      (fun r W => (D.kernel X i r W *ᵥ pinBasis b) x) q V =
      (∑ j, D.kernel X i q V j a * liftBasisDeriv j (fun r => D.kernel X i r V x b) q) +
        liftBasisDeriv a (fun W => D.kernel X i q W x b) V := by
  classical
  simp only [liftAlong, kernel_basis, pinBasis_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

open Classical in
private theorem along_zero (h : SourceData D X i M) (hc : (X.per i).IsCoarse D.grid (X.per (i+1)))
    (hs : 2 ≤ Real.log D.strength) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a b : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n)
    (hfar : Real.log D.strength ^ 22 < X.liftParentDist D.grid i x.1 a.1 ∨
      Real.log D.strength ^ 22 < X.liftParentDist D.grid i x.1 b.1) :
    liftAlong (D.kernel X i) (pinBasis a)
      (fun r W => (D.kernel X i r W *ᵥ pinBasis b) x) q V = 0 := by
  rw [along_basis]
  let s := Real.log D.strength
  have hs' : 1 ≤ s := by linarith
  have hp : 2*s^18 ≤ s^22 := by
    rw [show (22:ℕ) = 18+4 by decide, pow_add]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (by have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 4; norm_num at hh; linarith)
      (pow_nonneg (zero_le_one.trans hs') 18)
  have h1 : s^18 ≤ s^22 := pow_le_pow_right₀ hs' (by decide)
  rcases hfar with ha | hb
  · rw [kernel_output_zero h x b a q V (h1.trans_lt ha), add_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : s^18 < (X.per i).dist x.1 j.1
    · rw [kernel_input_zero h x b j q V hj, mul_zero]
    · have hd := parentDist_triangle X D.grid i hc x.1 j.1 a.1
      have hja : s^18 < X.liftParentDist D.grid i j.1 a.1 := by linarith [le_of_not_gt hj]
      rw [h.range j a hja q V, zero_mul]
  · have hz : ∀ r W, D.kernel X i r W x b = 0 := h.range x b (h1.trans_lt hb)
    simp only [hz, basisDeriv_const, mul_zero, Finset.sum_const_zero, add_zero]

open Classical in
private theorem source_single_zero (h : SourceData D X i M) (hs : 1 ≤ Real.log D.strength)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n)
    (ha : Real.log D.strength ^ 22 < X.liftParentDist D.grid i x.1 a.1) :
    pinSource (D.kernel X i) q V (.inl a) x = 0 := by
  simp only [pinSource, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.1 = a.1
  · have hh : Real.log D.strength^18 < X.liftParentDist D.grid i x.1 j.1 := by
      rw [hj]
      exact (pow_le_pow_right₀ hs (by decide)).trans_lt ha
    rw [h.range x j hh q V, zero_mul]
  · rw [vertical_basis_range a j V hj, mul_zero]

open Classical in
private theorem bracket_zero (h : SourceData D X i M) (hc : (X.per i).IsCoarse D.grid (X.per (i+1)))
    (hs : 2 ≤ Real.log D.strength) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a b : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n)
    (hfar : Real.log D.strength ^ 22 < X.liftParentDist D.grid i x.1 a.1 ∨
      Real.log D.strength ^ 22 < X.liftParentDist D.grid i x.1 b.1) :
    pinBracket (D.kernel X i) (pinBasis a) (pinBasis b) q V x = 0 := by
  have hp : Real.log D.strength ^ 18 ≤ Real.log D.strength ^ 22 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hv : (D.kernel X i q V *ᵥ pinComm (pinBasis a) (pinBasis b)) x = 0 := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.1 = a.1 ∧ j.1 = b.1
    · have hh : Real.log D.strength ^ 18 < X.liftParentDist D.grid i x.1 j.1 := by
        rcases hfar with ha | hb
        · rw [hj.1]; exact hp.trans_lt ha
        · rw [hj.2]; exact hp.trans_lt hb
      change D.kernel X i q V x j * _ = 0
      rw [h.range x j hh q V, zero_mul]
    · rw [pinComm_basis_range a b j (not_and_or.mp hj), mul_zero]
  have hcomm : pinComm (D.kernel X i q V *ᵥ pinBasis a)
      (D.kernel X i q V *ᵥ pinBasis b) x = 0 := by
    apply comm_zero_at
    apply hfar.imp
    · intro ha τ
      rw [kernel_basis, h.range (x.1,τ) a (hp.trans_lt ha) q V]
    · intro hb τ
      rw [kernel_basis, h.range (x.1,τ) b (hp.trans_lt hb) q V]
  unfold pinBracket
  rw [hv, hcomm, along_zero h hc hs q V a b x hfar,
    along_zero h hc hs q V b a x hfar.symm]
  ring

theorem source_zero (h : SourceData D X i M) (hc : (X.per i).IsCoarse D.grid (X.per (i+1)))
    (hs : 2 ≤ Real.log D.strength) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (S : PinSource (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n)
    (hS : S ∉ sourceSupport D X i x.1) : pinSource (D.kernel X i) q V S x = 0 := by
  classical
  rcases S with a | ⟨a,b⟩
  · apply source_single_zero h (by linarith) q V a x
    simpa [sourceSupport, TorusChain.liftBlocks] using hS
  · change pinBracket _ _ _ _ _ _ = _
    apply bracket_zero h hc hs q V
    by_contra! h
    exact hS (by simp [sourceSupport, TorusChain.liftBlocks, h.1, h.2])

open Classical in
theorem sum_abs_supported {I : Type} [Fintype I] (S : Finset I) (f : I → ℝ)
    (B : ℝ) (hs : ∀ i ∉ S, f i = 0) (hb : ∀ i ∈ S, |f i| ≤ B) :
    |∑ i, f i| ≤ S.card*B := by
  have he : (∑ i, f i) = ∑ i ∈ S, f i :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hs i hi).symm
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hb).trans_eq (by simp))

open Classical in
theorem site_sum_abs {G : Type} [Fintype G] (n : ℕ) (x : G)
    (f : LiftLabel G n → ℝ) (B : ℝ) (hzero : ∀ j, j.1 ≠ x → f j = 0)
    (hval : ∀ j, |f j| ≤ B) :
    |∑ j, f j| ≤ Fintype.card (RotPlane n) * B := by
  let S : Finset (LiftLabel G n) := ({x} : Finset G) ×ˢ Finset.univ
  have hc : S.card = Fintype.card (RotPlane n) := by simp [S]
  rw [← hc]
  exact sum_abs_supported S f B
    (fun j hj => hzero j (by
      intro he
      exact hj (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he, Finset.mem_univ _⟩)))
    (fun j _ => hval j)

open Classical in
private theorem source_single_bound (h : SourceData D X i M)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n) :
    |pinSource (D.kernel X i) q V (.inl a) x| ≤
      Fintype.card (RotPlane n) * (M * (1+2*n)) := by
  unfold pinSource Matrix.mulVec dotProduct
  apply site_sum_abs n a.1
  · intro j hj
    rw [vertical_basis_range a j V hj, mul_zero]
  · intro j
    rw [abs_mul]
    exact mul_le_mul (h.value x j q V) (vertical_basis_bound a j V)
      (abs_nonneg _) (zero_le_one.trans h.M_one)

open Classical in
private theorem along_bound (h : SourceData D X i M) (N : ℝ)
    (hcard : ∀ a : LiftLabel (X.Grp (i+1)) n,
      ((columnSupport X D.grid i (Real.log D.strength) a).card:ℝ) ≤ N)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a b : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n) :
    |liftAlong (D.kernel X i) (pinBasis a)
      (fun r W => (D.kernel X i r W *ᵥ pinBasis b) x) q V| ≤ N*M^2+M := by
  rw [along_basis]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.outputDeriv x b a q V))
  refine (sum_abs_supported (columnSupport X D.grid i (Real.log D.strength) a)
    _ (M^2) ?_ ?_).trans (mul_le_mul_of_nonneg_right (hcard a) (sq_nonneg _))
  · intro j hj
    have hh : Real.log D.strength ^ 18 < X.liftParentDist D.grid i j.1 a.1 :=
      lt_of_not_ge (fun hh => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    rw [h.range j a hh q V, zero_mul]
  · intro j _
    rw [abs_mul, pow_two]
    exact mul_le_mul (h.value j a q V) (h.inputDeriv x b j q V)
      (abs_nonneg _) (zero_le_one.trans h.M_one)

open Classical in
private theorem bracket_bound (h : SourceData D X i M) (N : ℝ)
    (hcard : ∀ a : LiftLabel (X.Grp (i+1)) n,
      ((columnSupport X D.grid i (Real.log D.strength) a).card:ℝ) ≤ N)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (a b : LiftLabel (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n) :
    |pinBracket (D.kernel X i) (pinBasis a) (pinBasis b) q V x| ≤
      2*Fintype.card (RotPlane n)*M +
      2*(Fintype.card (RotPlane n)*M)^2 + 2*(N*M^2+M) := by
  let P := Fintype.card (RotPlane n)
  have hval : |(D.kernel X i q V *ᵥ pinComm (pinBasis a) (pinBasis b)) x| ≤
      P*(M*2) := by
    unfold Matrix.mulVec dotProduct
    apply site_sum_abs n a.1
    · intro j hj
      rw [pinComm_basis_range a b j (.inl hj), mul_zero]
    · intro j
      rw [abs_mul]
      exact mul_le_mul (h.value x j q V) (pinComm_basis_bound a b j)
        (abs_nonneg _) (zero_le_one.trans h.M_one)
  have hsum (a : LiftLabel (X.Grp (i+1)) n) :
      (∑ τ, |(D.kernel X i q V *ᵥ pinBasis a) (x.1,τ)|) ≤ P*M := by
    simp only [kernel_basis]
    exact (Finset.sum_le_sum fun τ _ => h.value (x.1,τ) a q V).trans_eq (by simp [P])
  have hcomm := (comm_bound (D.kernel X i q V *ᵥ pinBasis a)
    (D.kernel X i q V *ᵥ pinBasis b) x).trans
    (show 2*(∑ τ, |(D.kernel X i q V *ᵥ pinBasis a) (x.1,τ)|)*
      (∑ τ, |(D.kernel X i q V *ᵥ pinBasis b) (x.1,τ)|) ≤ 2*(P*M)^2 by
        have hh := mul_le_mul (hsum a) (hsum b)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity [h.M_one])
        nlinarith [hh])
  have hAB := along_bound h N hcard q V a b x
  have hBA := along_bound h N hcard q V b a x
  unfold pinBracket
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hval hcomm)) hAB)) hBA) |>.trans_eq ?_
  dsimp [P]
  ring

theorem source_bound (h : SourceData D X i M) (N : ℝ) (hN : 0 ≤ N)
    (hcard : ∀ a : LiftLabel (X.Grp (i+1)) n,
      ((columnSupport X D.grid i (Real.log D.strength) a).card:ℝ) ≤ N)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (S : PinSource (X.Grp (i+1)) n) (x : LiftLabel (X.Grp i) n) :
    |pinSource (D.kernel X i) q V S x| ≤
      Fintype.card (RotPlane n) * (M * (1+2*n)) +
      2*Fintype.card (RotPlane n)*M + 2*(Fintype.card (RotPlane n)*M)^2 + 2*(N*M^2+M) := by
  have hM := zero_le_one.trans h.M_one
  rcases S with a | ⟨a,b⟩
  · refine (source_single_bound h q V a x).trans ?_
    have h₁ : 0 ≤ 2*(Fintype.card (RotPlane n):ℝ)*M := by positivity
    have h₂ : 0 ≤ 2*(Fintype.card (RotPlane n)*M)^2 := by positivity
    have h₃ : 0 ≤ 2*(N*M^2+M) := by positivity
    linarith
  · refine (bracket_bound h N hcard q V a b x).trans ?_
    nlinarith [show 0 ≤ (Fintype.card (RotPlane n):ℝ)*(M*(1+2*n)) by positivity]

end
end SigmaModel.PinLocalResidual

