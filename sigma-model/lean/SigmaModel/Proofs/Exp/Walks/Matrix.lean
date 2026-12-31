module

public import SigmaModel.Proofs.Exp.Walks.Convergence
public import SigmaModel.Statements.Exp.Assembly

/-! MatrixWalkConvergence (L1598–L1625).
The restricted absolute walks give a contraction on each retained set of sites.
The restriction is contained in the guard of the matrix label. -/

public section

open scoped Matrix

namespace SigmaModel
namespace MatrixWalkConvergence

open Classical in
private theorem planeBall_mono {c : Lattice} {r R : ℝ} (h : r ≤ R) :
    planeBall c r ⊆ planeBall c R := by
  intro z hz
  unfold planeBall at hz ⊢
  obtain ⟨hbox, hdist⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨?_, hdist.trans h⟩
  apply Finset.Icc_subset_Icc _ _ hbox
  · intro i
    have hc : (⌈r⌉₊ : ℤ) ≤ ⌈R⌉₊ := by exact_mod_cast Nat.ceil_mono h
    dsimp
    omega
  · intro i
    have hc : (⌈r⌉₊ : ℤ) ≤ ⌈R⌉₊ := by exact_mod_cast Nat.ceil_mono h
    dsimp
    omega

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

open Classical in
private theorem wide_subset_support (o : G') {R P : Finset G'} (hR : R ⊆ P) :
    wide X.g X.T' X.M 1 R ⊆ X.supp (.term (.mat 2) o P 0) := by
  change wide X.g X.T' X.M 1 R ⊆ wide X.g X.T' X.M
    (if (StepLabel.term (.mat 2) o P 0 : StepLabel G G').IsMark then 50 else 20) (insert o P)
  simp only [StepLabel.IsMark]
  intro y hy
  obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_of_mem (hR hv), ?_⟩
  refine Finset.mem_image.mpr ⟨z, planeBall_mono ?_ hz, rfl⟩
  gcongr
  norm_num

open Classical in
private theorem good_mono {s : StepState n G G'} {B S : Finset G'} (hB : B ⊆ S)
    (h : X.IsGood s S) : X.IsGood s B := by
  intro f hf hm
  apply h f _ hm
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product] at hf ⊢
  exact ⟨⟨hB hf.1.1, hf.1.2⟩, hB hf.2⟩

private theorem quotient_dist_nonneg (x y : G) : 0 ≤ X.T.dist x y := by
  have : Nonempty {z : Lattice // X.T.proj z = y - x} := ⟨⟨_, X.T.proj_lift _⟩⟩
  exact le_ciInf fun _ => Real.sqrt_nonneg _

open Classical in
private theorem weighted_entry (K : ℝ) (hK : 0 ≤ K) {s : StepState n G G'}
    {R : Finset G'} (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) (i j : X.freeIn s R) :
    |D i j| ≤ (Matrix.of fun v w : X.freeIn s R =>
      |D v w| * Real.exp (X.T.dist v w / K)) i j := by
  simp only [Matrix.of_apply]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (div_nonneg (quotient_dist_nonneg X i j) hK))

end MatrixWalkConvergence

open Classical in
theorem MatrixWalkConvergence.proof_of (hMatrix : RestrictedMatrixWalkDomain.Stmt)
    (hWindow : RestrictedWindowDomain.Stmt) : MatrixWalkConvergence.Stmt := by
  intro n Cl hn hCl
  obtain ⟨m, L₁, P₁, h₁⟩ := hMatrix n Cl hn hCl
  obtain ⟨_, L₂, P₂, h₂⟩ := hWindow n Cl hn hCl
  refine ⟨m, max L₁ L₂, max P₁ P₂, ?_⟩
  intro L hL σ a
  obtain ⟨W₁, hW₁, h₁⟩ := h₁ L ((le_max_left _ _).trans hL) σ a
  obtain ⟨W₂, _, h₂⟩ := h₂ L ((le_max_right _ _).trans hL) σ a
  refine ⟨max W₁ W₂, hW₁.trans (le_max_left _ _), ?_⟩
  intro W hW
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ W ((le_max_left _ _).trans hW)
  obtain ⟨C₂, _, h₂⟩ := h₂ W ((le_max_right _ _).trans hW)
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro Kc hKc
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ Kc ((le_max_left _ _).trans hKc)
  obtain ⟨K₂, _, h₂⟩ := h₂ Kc ((le_max_right _ _).trans hKc)
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro P hP
  obtain ⟨H₁, h₁⟩ := h₁ P ((le_max_left _ _).trans hP)
  obtain ⟨H₂, h₂⟩ := h₂ P ((le_max_right _ _).trans hP)
  refine ⟨max H₁ H₂, ?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ heq hreg
  have hm := h₁ H ((le_max_left _ _).trans hH) k hk X₀ hX₀
    𝕜 G G' X r δ κ heq (hreg.mono (le_max_left _ _))
  have hw := h₂ H ((le_max_right _ _).trans hH) k hk X₀ hX₀
    𝕜 G G' X r δ κ heq (hreg.mono (le_max_right _ _))
  intro s o P'
  dsimp only
  intro hS hgood R hR x residual
  have hsub := MatrixWalkConvergence.wide_subset_support X o hR
  have mg := hm s R (hsub.trans hS) (MatrixWalkConvergence.good_mono X hsub hgood)
  obtain ⟨_, _, _, hu, _, _⟩ := hw s R
  obtain ⟨hsmall, hs, hzero, _, _, _, hpos⟩ := mg
  let A := X.walkA s R
  let C := X.walkC s R
  let U := Matrix.of fun i j : X.freeIn s R =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 i j
  let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
    Matrix.of fun i j => |D i j| * Real.exp (X.T.dist i j / K₁)
  have hK : 0 ≤ K₁ := by linarith
  exact MatrixWalkConvergence.series_of_envelopes X.b A C U (abs A) (abs C) (abs U)
    (X.walkT s R) x residual hu
    (MatrixWalkConvergence.weighted_entry X K₁ hK A)
    (MatrixWalkConvergence.weighted_entry X K₁ hK C)
    (fun i j => by simpa only [abs_neg] using
      MatrixWalkConvergence.weighted_entry X K₁ hK U i j)
    hK₁ (by positivity) hsmall hs hzero (fun k hk i => (hpos k hk).2.2.1 i)

end SigmaModel
