module

public import SigmaModel.Proofs.Step.FormalBounds.KernelBounds

/-!
# Uniform bounds over admitted carriers (L1943, L1962)

Existential scalar bounds are obtained before choosing the input grid or
period. The same local estimate is used on the plane and on every quotient.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

/-- Fixed parameters for the formal coefficient estimates. -/
structure BoundParams where
  n : ℕ
  l : ℕ
  c₀ : ℝ
  c : ℝ
  B : ℝ
  σ : ℕ × ℕ → ℝ

/-- An arbitrary input to the coefficient estimates at the fixed parameters. -/
structure BoundData (p : BoundParams) where
  X : Type
  X' : Type
  groupX : AddCommGroup X
  groupX' : AddCommGroup X'
  I : @FormalInput X X' groupX groupX'
  lawful : I.grid.IsLawful
  side_eq : I.grid.side = p.l
  coarse : I.fine.IsCoarse I.grid I.coarse
  n_eq : I.n = p.n
  c₀_eq : I.c₀ = p.c₀
  nonempty : I.sym.Nonempty
  small : I.ops.SmallOn I.grid I.fine I.coarse p.c p.B
  box : InBox p.σ (fun _ => p.B) I.poly

attribute [instance] BoundData.groupX BoundData.groupX'

variable {p : BoundParams}

/-- A fine site associated with an index on each admitted input. -/
abbrev SiteMap (H : BoundData p → Type) := ∀ d, H d → d.X

/-- Uniform local scalar bounds, with a rate that may be decreased. -/
@[expose] def UniformScalar {H : BoundData p → Type} (s : SiteMap H)
    (F : ∀ d, H d → Formal d.X d.X') : Prop :=
  ∃ K D r : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ 0 < r ∧
    ∀ d a, 0 ≤ a → a ≤ r → LocalScalar d.I a (s d) (F d) K D

/-- Uniform local vector bounds, with a rate that may be decreased. -/
@[expose] def UniformVector {H : BoundData p → Type} (s : SiteMap H)
    (U : ∀ d, H d → FormalVec d.X d.X') : Prop :=
  ∃ K D r : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ 0 < r ∧
    ∀ d a, 0 ≤ a → a ≤ r → LocalVector d.I a (s d) (U d) K D

/-- Uniform exponential row and column bounds. -/
@[expose] def UniformKernel {H J : BoundData p → Type} (s : SiteMap H) (t : SiteMap J)
    (A : ∀ d, H d → J d → ℝ) : Prop :=
  ∃ R C r : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ 0 < r ∧ ∀ d,
    KernelLe (fun i j => d.I.fine.dist (s d i) (t d j)) r (A d) R C

variable {H J : BoundData p → Type} {s : SiteMap H} {t : SiteMap J}

theorem uniform_scalar_add {F J : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) (hJ : UniformScalar s J) :
    UniformScalar s (fun d x => F d x + J d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  obtain ⟨L, E, q, hL, hE, hq, hJ⟩ := hJ
  refine ⟨K + L, D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har
  exact local_scalar_add ha hK hL hD hE (hF d a ha (har.trans (min_le_left _ _)))
    (hJ d a ha (har.trans (min_le_right _ _)))

theorem uniform_scalar_neg {F : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) : UniformScalar s (fun d x => -F d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  exact ⟨K, D, r, hK, hD, hr, fun d a ha har => local_scalar_neg (hF d a ha har)⟩

theorem uniform_scalar_sub {F J : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) (hJ : UniformScalar s J) :
    UniformScalar s (fun d x => F d x - J d x) := by
  simpa only [sub_eq_add_neg] using uniform_scalar_add hF (uniform_scalar_neg hJ)

theorem uniform_scalar_mul {F J : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) (hJ : UniformScalar s J) :
    UniformScalar s (fun d x => F d x * J d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  obtain ⟨L, E, q, hL, hE, hq, hJ⟩ := hJ
  refine ⟨8 * (K * L), D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har
  exact local_scalar_mul (hF d a ha (har.trans (min_le_left _ _)))
    (hJ d a ha (har.trans (min_le_right _ _)))

theorem uniform_scalar_smul {F : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) (k : ℝ) : UniformScalar s (fun d x => k • F d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  exact ⟨|k| * K, D, r, by positivity, hD, hr, fun d a ha har =>
    local_scalar_smul (hF d a ha har) k⟩

theorem uniform_scalar_gpow (j : ℕ) :
    UniformScalar s (fun _ _ => formalG ^ j) :=
  ⟨1, 0, 1, zero_le_one, le_rfl, zero_lt_one, fun _ _ ha _ => local_scalar_gpow ha j⟩

theorem uniform_scalar_one : UniformScalar s (fun _ _ => 1) :=
  ⟨1, 0, 1, zero_le_one, le_rfl, zero_lt_one, fun _ _ ha _ => local_scalar_one ha⟩

theorem uniform_scalar_pow {F : ∀ d, H d → Formal d.X d.X'}
    (hF : UniformScalar s F) (k : ℕ) : UniformScalar s (fun d x => F d x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (uniform_scalar_one (s := s))
  | succ k ih => simpa only [pow_succ] using uniform_scalar_mul ih hF

theorem uniform_sqrt {F : ∀ d, H d → Formal d.X d.X'} (hF : UniformScalar s F) :
    UniformScalar s (fun d x => formalSqrt (F d x)) :=
  uniform_scalar_sub (uniform_scalar_sub (uniform_scalar_sub uniform_scalar_one
    (uniform_scalar_smul hF (1 / 2))) (uniform_scalar_smul (uniform_scalar_pow hF 2) (1 / 8)))
    (uniform_scalar_smul (uniform_scalar_pow hF 3) (1 / 16))

theorem uniform_invSqrt {F : ∀ d, H d → Formal d.X d.X'} (hF : UniformScalar s F) :
    UniformScalar s (fun d x => formalInvSqrt (F d x)) :=
  uniform_scalar_add (uniform_scalar_add (uniform_scalar_add uniform_scalar_one
    (uniform_scalar_smul hF (1 / 2))) (uniform_scalar_smul (uniform_scalar_pow hF 2) (3 / 8)))
    (uniform_scalar_smul (uniform_scalar_pow hF 3) (5 / 16))

theorem uniform_halfLog {F : ∀ d, H d → Formal d.X d.X'} (hF : UniformScalar s F) :
    UniformScalar s (fun d x => formalHalfLog (F d x)) :=
  uniform_scalar_add (uniform_scalar_add (uniform_scalar_smul hF (1 / 2))
    (uniform_scalar_smul (uniform_scalar_pow hF 2) (1 / 4)))
    (uniform_scalar_smul (uniform_scalar_pow hF 3) (1 / 6))

theorem uniform_vector_add {U V : ∀ d, H d → FormalVec d.X d.X'}
    (hU : UniformVector s U) (hV : UniformVector s V) :
    UniformVector s (fun d x => U d x + V d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hU⟩ := hU
  obtain ⟨L, E, q, hL, hE, hq, hV⟩ := hV
  refine ⟨K + L, D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har
  exact local_vector_add ha hK hL hD hE (hU d a ha (har.trans (min_le_left _ _)))
    (hV d a ha (har.trans (min_le_right _ _)))

theorem uniform_vector_neg {U : ∀ d, H d → FormalVec d.X d.X'}
    (hU : UniformVector s U) : UniformVector s (fun d x => -U d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hU⟩ := hU
  exact ⟨K, D, r, hK, hD, hr, fun d a ha har => local_vector_neg (hU d a ha har)⟩

theorem uniform_vector_sub {U V : ∀ d, H d → FormalVec d.X d.X'}
    (hU : UniformVector s U) (hV : UniformVector s V) :
    UniformVector s (fun d x => U d x - V d x) := by
  simpa only [sub_eq_add_neg] using uniform_vector_add hU (uniform_vector_neg hV)

theorem uniform_vector_smul {F : ∀ d, H d → Formal d.X d.X'}
    {U : ∀ d, H d → FormalVec d.X d.X'} (hF : UniformScalar s F) (hU : UniformVector s U) :
    UniformVector s (fun d x => F d x • U d x) := by
  obtain ⟨K, D, r, hK, hD, hr, hF⟩ := hF
  obtain ⟨L, E, q, hL, hE, hq, hU⟩ := hU
  refine ⟨8 * (K * L), D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har
  exact local_vector_smul (hF d a ha (har.trans (min_le_left _ _)))
    (hU d a ha (har.trans (min_le_right _ _)))

theorem uniform_dot {U V : ∀ d, H d → FormalVec d.X d.X'}
    (hU : UniformVector s U) (hV : UniformVector s V) :
    UniformScalar s (fun d x => formalDot (U d x) (V d x)) := by
  obtain ⟨K, D, r, hK, hD, hr, hU⟩ := hU
  obtain ⟨L, E, q, hL, hE, hq, hV⟩ := hV
  refine ⟨64 * (K * L), D + E, min r q, by positivity, by positivity, lt_min hr hq, ?_⟩
  intro d a ha har
  exact local_dot ha (hU d a ha (har.trans (min_le_left _ _)))
    (hV d a ha (har.trans (min_le_right _ _)))

theorem uniform_tang {U V : ∀ d, H d → FormalVec d.X d.X'}
    (hU : UniformVector s U) (hV : UniformVector s V) :
    UniformVector s (fun d x => formalTang (U d x) (V d x)) :=
  uniform_vector_sub hV (uniform_vector_smul (uniform_dot hU hV) hU)

theorem uniform_outSpin :
    UniformVector (p := p) (fun d => d.I.fine.blockBase d.I.grid d.I.coarse) (fun _ => outSpin) :=
  ⟨17000, 6, 1, by norm_num, by norm_num, zero_lt_one,
    fun d a ha _ => local_outSpin d.I ha d.lawful d.coarse⟩

theorem uniform_ref : UniformVector (p := p) (fun d => (id : d.X → d.X)) (fun d => d.I.ref) := by
  refine ⟨17000 * Real.exp (12 * p.l), 6, 1, by positivity, by norm_num, zero_lt_one, ?_⟩
  intro d a ha har
  simpa only [d.side_eq, mul_one] using local_ref d.I ha har d.lawful d.coarse

theorem uniform_noise :
    UniformVector (p := p) (fun d => (id : d.X → d.X)) (fun _ x => legVec (.noise x)) :=
  ⟨1, 1, 1, zero_le_one, zero_le_one, zero_lt_one, fun d _ ha _ => local_noise d.I ha⟩

theorem uniform_vector_kernel {U : ∀ d, J d → FormalVec d.X d.X'} {A : ∀ d, H d → J d → ℝ}
    (hA : UniformKernel s t A) (hU : UniformVector t U) :
    UniformVector s (fun d => kerVec (A d) (U d)) := by
  obtain ⟨R, C, r, hR, hC, hr, hA⟩ := hA
  obtain ⟨K, D, q, hK, hD, hq, hU⟩ := hU
  have hD' : 0 < D + 1 := by positivity
  refine ⟨R * K, D, min q (r / (D + 1)), by positivity, hD, lt_min hq (div_pos hr hD'), ?_⟩
  intro d a ha har
  have h := (le_div_iff₀ hD').mp (har.trans (min_le_right _ _))
  exact local_vector_kernel ha hK hD (by linarith) (hU d a ha (har.trans (min_le_left _ _))) (hA d)

end SigmaModel.FormalBoundsEstimates
