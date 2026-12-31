module

public import SigmaModel.Proofs.Step.PolynomialSums.Kernels
public import SigmaModel.Proofs.Step.PolynomialSums.Vector

/-! Uniform bounds on the fine spins for `FormalPolynomialSums` (L1904–L1927, L1962). -/

public section

namespace SigmaModel.PolynomialSums

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem uniform_vec_sum_elim {X X' A B : Type}
    {U : A → FormalVec X X'} {V : B → FormalVec X X'}
    (hU : UniformVec U) (hV : UniformVec V) :
    UniformVec (Sum.elim U V) := by
  intro j m
  obtain ⟨C, hC, hU⟩ := hU j m
  obtain ⟨D, _, hV⟩ := hV j m
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  rintro ⟨p, a⟩
  cases p with
  | inl x => exact (hU (x, a)).trans (le_max_left _ _)
  | inr y => exact (hV (y, a)).trans (le_max_right _ _)

/-- The coefficient bounds for the affine offset and the mean hold uniformly over fine sites. -/
private theorem uniform_chart (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) : UniformVec I.chart := by
  obtain ⟨hrows, hrows', hM, hfull, hC⟩ := input_kernel_bounds I hc h
  have href : UniformVec I.ref := uniform_vec_reindex uniform_outSpin I.parent
  have hdual : UniformVec I.dual := uniform_kernel hrows' uniform_outSpin
  have hcarry : UniformVec I.carry := uniform_kernel hM hdual
  have hoff : UniformVec I.offset := by
    unfold FormalInput.offset FormalInput.physicalAt
    exact uniform_vec_sub (uniform_vec_sum_elim (uniform_kernel hrows href)
      (uniform_vec_sub uniform_outSpin uniform_outSpin)) hcarry
  have hmean : UniformVec I.mean :=
    uniform_vec_neg (uniform_tang href (uniform_kernel hC
      (uniform_tang href (uniform_kernel hfull hoff))))
  exact uniform_vec_add hmean
    (uniform_vec_smul (uniform_const formalG) (uniform_tang href (uniform_legVec Leg.noise)))

theorem uniform_fineSpin (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) : UniformVec I.fineSpin := by
  have hchart := uniform_chart I hc h
  have href : UniformVec I.ref := uniform_vec_reindex uniform_outSpin I.parent
  exact uniform_vec_add (uniform_vec_smul (uniform_sqrt (uniform_dot hchart hchart)) href)
    hchart

theorem uniform_relative (I : FormalInput G G') (o : G) {c B : ℝ} (hc : 0 ≤ c)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) : UniformVec (I.relative o) :=
  uniform_tang (uniform_vec_reindex (uniform_fineSpin I hc h) (fun _ => o))
    (uniform_vec_reindex (uniform_fineSpin I hc h) (fun r => o + I.fine.proj (toLattice r)))

end SigmaModel.PolynomialSums
