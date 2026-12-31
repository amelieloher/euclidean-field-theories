module

public import YMFlow.M1.Defs.Forms
public import YMFlow.Defs.BlockAverage
public import YMFlow.Defs.Construction

/-!
# The Gaussian step on `ℤ⁴`

the working note for M1, Definition 4.1 (sections/03-perturbative.tex:22-44 and sections/06-linear.tex quoted there):
the tree `𝒯`, the linearised block average `T̄A = TA + ∇ψ_A` on real fields, the step `K ↦ K'` of
(e.linearstep), the covariance `Γ`, the minimiser `J`, the forms `K_m`, and `J_{m,j}`.

All operators of this file act in the same way on each component of a field (note:614), so they are
real kernels (the Core's `Kern`) acting on real fields. Every definition is total:
* the step `K'` is defined by the infimum in (e.linearstep), read as in the note (note:612) as the
  infimum over the square summable fields which vanish on `𝒯`, and polarisation;
* `Γ` is defined by polarisation of the Legendre supremum `sup_A {2⟨f,A⟩ - ⟨A,MA⟩}`, which is
  `⟨f, M⁻¹ f⟩` when the compression `M` of `K + T̄*T̄` to the free links is bounded below;
* `J = Γ T̄*` as a kernel.
That `M` is invertible, that the infimum is attained exactly at `JB`, and (e.square), are
Statement 4.9(i) (`Fluctuation.Stmt`); they are not used to define the objects.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

/-! ## Kernels acting on fields, square summable fields -/

/-- The action `(K B)_e = Σ_f K(e,f) B_f` of a real kernel on a field with values in a real vector
space (the same on each component). A `tsum`: it converges absolutely when the rows of `K` are
summable and `B` is bounded, or when `B` has finite support, which is the case at every use. -/
def Kern.act {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] (K : Kern)
    (B : Field ℤ M) : Field ℤ M :=
  fun e => ∑' f, K e f • B f

/-- A real field is square summable. -/
def Memℓ2 (A : Field ℤ ℝ) : Prop := Summable fun e => A e ^ 2

/-- `⟨A, A'⟩ = Σ_e A_e A'_e`. -/
def l2inner (A A' : Field ℤ ℝ) : ℝ := ∑' e, A e * A' e

/-- `‖A‖² = Σ_e A_e²`. -/
def l2sq (A : Field ℤ ℝ) : ℝ := ∑' e, A e ^ 2

/-- The pairing `⟨A, K A'⟩`. For square summable fields and a kernel with summable rows and columns
it converges absolutely (Schur); for finitely supported fields it is the Core's finite sum
`Kern.quad` (`Kern.pair_eq_quad`). -/
def Kern.pair (K : Kern) (A A' : Field ℤ ℝ) : ℝ := l2inner A (K.act A')

/-- On finitely supported fields the pairing is the Core's finite quadratic form. -/
theorem Kern.pair_eq_quad (K : Kern) (A : Link ℤ →₀ ℝ) : K.pair A A = K.quad A := by
  classical
  have hact : ∀ e, K.act (⇑A) e = ∑ f ∈ A.support, K e f * A f := by
    intro e
    unfold Kern.act
    rw [tsum_eq_sum (s := A.support)]
    · simp [smul_eq_mul]
    · intro f hf
      simp [Finsupp.notMem_support_iff.1 hf]
  unfold Kern.pair l2inner Kern.quad
  rw [tsum_eq_sum (s := A.support)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [hact, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  · intro e he
    simp [Finsupp.notMem_support_iff.1 he]

/-- The identity kernel. -/
def Kern.idK : Kern := fun e f => if e = f then 1 else 0

/-- The composition `(K K')(e,f) = Σ_g K(e,g) K'(g,f)`. -/
def Kern.comp (K K' : Kern) : Kern := fun e f => ∑' g, K e g * K' g f

/-- The identity kernel is a left unit of the composition. -/
theorem Kern.idK_comp (K : Kern) : Kern.idK.comp K = K := by
  funext e f
  unfold Kern.comp Kern.idK
  rw [tsum_eq_single e]
  · simp
  · intro g hg
    simp [Ne.symm hg]

/-! ## The block parameters, the tree and `T̄` on real fields -/

/-- The data of Axiom a.average which enter the Gaussian objects: the block factor `b`, the number
`r` of the weight `w`, the radius `R₀` and the kernel `ψ` (note, Section 4: "the constants depend
only on `b`, `r`, `R₀`, `w`, `ψ`"). -/
structure BlockParams where
  /-- The block factor. -/
  b : ℕ
  /-- The number of independent uniform points in the weight `w`. -/
  r : ℕ
  /-- The radius of the block average. -/
  R₀ : ℕ
  /-- The kernel of `ψ_A`. -/
  ψ : Link ℤ → ℝ

/-- The block parameters of a construction. -/
def Construction.params {N : ℕ} {ε : ℝ} (K : Construction N ε) : BlockParams :=
  ⟨K.b, K.r, K.R₀, K.ψ⟩

/-- The tree `𝒯` (note, Definition 4.1: "the set of links of a spanning tree of the cell
`{0,…,b-1}⁴`, together with the translates of these links by the vectors of `bℤ⁴`"). The note leaves
the spanning tree free; we fix the axial tree of Definition 5.12, which is also the tree of the paths
`π_x` of Definition 6.6: with `r = x mod b`, the link `(x,i)` belongs to `𝒯` iff `r_i + 1 < b` (both
endpoints in the cell of `x`) and `r_l = 0` for every `l > i`. -/
def inTree (b : ℕ) (e : Link ℤ) : Prop :=
  e.1 e.2 % (b : ℤ) + 1 < b ∧ ∀ l : Dir, e.2 < l → e.1 l % (b : ℤ) = 0

instance (b : ℕ) : DecidablePred (inTree b) := fun e => by unfold inTree; infer_instance

/-- The square summable real fields which vanish on `𝒯` (the space `ℓ²_𝒯` of the note). -/
def FreeL2 (b : ℕ) (A : Field ℤ ℝ) : Prop := Memℓ2 A ∧ ∀ e, inTree b e → A e = 0

/-- The map `A ↦ T A + ∇ψ_A` on fields with values in any real vector space, with the formula of the
Core's `Tbar` (sections/02-construction.tex:26-30): `T` averages `A` over the `b` links
`by + z + j e_i`, `j < b`, with the weight `w` of `r` uniform points of the centred cube, and `ψ_A` is
the linear function `Σ_f ψ(f) A_{f+by}`. -/
def TbarM {M : Type} [AddCommGroup M] [Module ℝ M] (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ M)
    (e : Link ℤ) : M :=
  (((centredCube b).card : ℝ)⁻¹ ^ r •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ j ∈ Finset.range b,
      A (coarseZ b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2)) +
  ((∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b e.tgt, f.2)) -
    ∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b e.1, f.2))

/-- For Lie fields, `TbarM` is the Core's `Tbar`. -/
theorem TbarM_eq_Tbar {N : ℕ} (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ (Lie N)) :
    TbarM b r R₀ ψ A = Tbar b r R₀ ψ A := rfl

/-- `T̄` acts in the same way on each component: on the field `A_e X` it gives `(T̄A)_f X`. -/
theorem TbarM_smul {N : ℕ} (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ ℝ) (X : Lie N) (f : Link ℤ) :
    TbarM b r R₀ ψ (fun e => A e • X) f = TbarM b r R₀ ψ A f • X := by
  unfold TbarM
  simp only [Finset.sum_smul, add_smul, sub_smul, smul_eq_mul, mul_smul]

/-- `T̄` on real fields for the block parameters `p`. -/
def BlockParams.Tb (p : BlockParams) (A : Field ℤ ℝ) : Field ℤ ℝ := TbarM p.b p.r p.R₀ p.ψ A

/-- The kernel of `T̄`: `T̄(f,e)` is the coefficient of `A_e` in `(T̄A)_f` (coarse `f`, fine `e`). -/
def BlockParams.TbKern (p : BlockParams) : Kern := fun f e => p.Tb (Pi.single e 1) f

/-! ## The step `K ↦ K'`, `Γ` and `J` on `ℤ⁴` -/

/-- The expression in braces of (e.linearstep): `½⟨A,KA⟩ + ½‖B - T̄A‖²`. -/
def stepEnergy (p : BlockParams) (K : Kern) (B A : Field ℤ ℝ) : ℝ :=
  K.pair A A / 2 + l2sq (B - p.Tb A) / 2

/-- The infimum of (e.linearstep) over the square summable fields which vanish on `𝒯`
(note:612); it is `½⟨B, K'B⟩`. -/
def stepInf (p : BlockParams) (K : Kern) (B : Field ℤ ℝ) : ℝ :=
  ⨅ A : {A : Field ℤ ℝ // FreeL2 p.b A}, stepEnergy p K B A.1

/-- The unit field `1_e` (note:614). -/
def unitField (e : Link ℤ) : Field ℤ ℝ := Pi.single e 1

/-- The form `K'` of (e.linearstep), by polarisation of `B ↦ 2·stepInf(B) = ⟨B, K'B⟩`:
`K'(f,f') = stepInf(1_f + 1_f') - stepInf(1_f) - stepInf(1_f')` (note, Definition 4.1). -/
def Kern.prime (p : BlockParams) (K : Kern) : Kern := fun f f' =>
  stepInf p K (unitField f + unitField f') - stepInf p K (unitField f) - stepInf p K (unitField f')

/-- The Legendre supremum `sup_{A ∈ ℓ²_𝒯} {2⟨g,A⟩ - ⟨A,MA⟩}` with `⟨A,MA⟩ = ⟨A,KA⟩ + ‖T̄A‖²`; it is
`⟨g, M⁻¹ g⟩` for `g` vanishing on `𝒯` when `M ≥ c > 0` on `ℓ²_𝒯`. -/
def gammaSup (p : BlockParams) (K : Kern) (g : Field ℤ ℝ) : ℝ :=
  ⨆ A : {A : Field ℤ ℝ // FreeL2 p.b A}, 2 * l2inner g A.1 - (K.pair A.1 A.1 + l2sq (p.Tb A.1))

/-- The covariance `Γ = M⁻¹`, extended by zero to the links of `𝒯` (note, Definition 4.1), by
polarisation of `gammaSup`. -/
def Kern.gamma (p : BlockParams) (K : Kern) : Kern := fun e e' =>
  if inTree p.b e ∨ inTree p.b e' then 0 else
    (gammaSup p K (unitField e + unitField e') - gammaSup p K (unitField e) -
      gammaSup p K (unitField e')) / 2

/-- The minimiser map `J = Γ T̄*` as a kernel from coarse to fine links (note, Definition 4.1 and
Statement 4.9(i): "the minimum … is attained at the single field `JB = ΓT̄*B`"). -/
def Kern.jmap (p : BlockParams) (K : Kern) : Kern := fun e f =>
  ∑' e', K.gamma p e e' * p.TbKern f e'

/-! ## The forms `K_m` and the maps `J_{m,j}` -/

/-- `K_0 = curl* curl` as a kernel: `K_0(e,e') = Σ_p curl(1_e)(p) curl(1_e')(p)`, the sum over the
plaquettes with a boundary link `e` (note, Definition 4.1; `Kern.quad curlKern A = curlSq A`,
`curlKern_quad`). -/
def curlKern : Kern := fun e e' =>
  ∑ q ∈ plaqAround {e}, curl (unitField e) q * curl (unitField e') q

/-- The forms `K_0 = curl*curl`, `K_{m+1} = (K_m)'` (note, Definition 4.1). -/
def Kseq (p : BlockParams) : ℕ → Kern
  | 0 => curlKern
  | m + 1 => (Kseq p m).prime p

/-- `J_m = J[K_m]`. -/
def Jseq (p : BlockParams) (m : ℕ) : Kern := (Kseq p m).jmap p

/-- `Γ_m = Γ[K_m]`. -/
def Gseq (p : BlockParams) (m : ℕ) : Kern := (Kseq p m).gamma p

/-- `J_{m,j} = J_m J_{m+1} ⋯ J_{m+j-1}`, `J_{m,0} = 1` (note, Definition 4.1). -/
def Jmulti (p : BlockParams) (m : ℕ) : ℕ → Kern
  | 0 => Kern.idK
  | j + 1 => (Jmulti p m j).comp (Jseq p (m + j))

/-- `J_{m,1} = J_m`. -/
theorem Jmulti_one (p : BlockParams) (m : ℕ) : Jmulti p m 1 = Jseq p m := by
  simp [Jmulti, Kern.idK_comp]

/-- The covariance `Σ_{i<j} J_{m,i} Γ_{m+i} J_{m,i}*` of the field `Z_{m,j} = Σ_{i<j} J_{m,i} Z_{m+i}`
with independent `Z_{m+i}` (note, Statement 4.15). -/
def covMulti (p : BlockParams) (m j : ℕ) : Kern := fun e e' =>
  ∑ i ∈ Finset.range j, ∑' g, ∑' g', Jmulti p m i e g * Gseq p (m + i) g g' * Jmulti p m i e' g'

/-- The covariance of `Z_{m,1}` is `Γ_m`. -/
theorem covMulti_one (p : BlockParams) (m : ℕ) : covMulti p m 1 = Gseq p m := by
  funext e e'
  simp only [covMulti, Finset.range_one, Finset.sum_singleton, Jmulti, Kern.idK, add_zero]
  rw [tsum_eq_single e]
  · rw [tsum_eq_single e']
    · simp
    · intro g hg
      simp [Ne.symm hg]
  · intro g hg
    simp [Ne.symm hg]

/-! ## `K_0` is `curl* curl` -/

/-- A plaquette with a boundary link in `S` belongs to `plaqAround S` (as in the Core's
`Proofs/Convergence.lean`). -/
theorem mem_plaqAround_of {S : Finset (Link ℤ)} {p : Plaq ℤ} (h : ∃ k, p.links k ∈ S) :
    p ∈ plaqAround S := by
  obtain ⟨k, hk⟩ := h
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨p.links k, hk, Finset.mem_image.2 ?_⟩, ⟨k, hk⟩⟩
  obtain ⟨y, ij⟩ := p
  fin_cases k
  · exact ⟨(0, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(1, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(2, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(0, ij), Finset.mem_univ _, by simp [Plaq.links]⟩

theorem unitField_apply (e x : Link ℤ) : unitField e x = if x = e then 1 else 0 := by
  simp [unitField, Pi.single_apply]

/-- The curl of `1_e` vanishes on the plaquettes without the boundary link `e`. -/
theorem curl_unitField_eq_zero {e : Link ℤ} {q : Plaq ℤ} (h : q ∉ plaqAround {e}) :
    curl (unitField e) q = 0 := by
  have hz : ∀ k, unitField e (q.links k) = 0 := fun k => by
    rw [unitField_apply, if_neg]
    intro hk
    exact h (mem_plaqAround_of ⟨k, by simp [hk]⟩)
  have h' : curl (unitField e) q = unitField e (q.links 0) + unitField e (q.links 1) -
      unitField e (q.links 2) - unitField e (q.links 3) := rfl
  rw [h', hz 0, hz 1, hz 2, hz 3]
  ring

/-- A finitely supported field is the combination of the unit fields of its support. -/
theorem finsupp_eq_sum_unitField (A : Link ℤ →₀ ℝ) (x : Link ℤ) :
    A x = ∑ e ∈ A.support, A e * unitField e x := by
  classical
  simp only [unitField_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.1 h

/-- The curl is linear: `curl A = Σ_e A_e curl(1_e)`. -/
theorem curl_eq_sum_unitField (A : Link ℤ →₀ ℝ) (q : Plaq ℤ) :
    curl (⇑A) q = ∑ e ∈ A.support, A e * curl (unitField e) q := by
  have h : curl (⇑A) q = A (q.links 0) + A (q.links 1) - A (q.links 2) - A (q.links 3) := rfl
  rw [h, finsupp_eq_sum_unitField A (q.links 0), finsupp_eq_sum_unitField A (q.links 1),
    finsupp_eq_sum_unitField A (q.links 2), finsupp_eq_sum_unitField A (q.links 3),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 : curl (unitField e) q = unitField e (q.links 0) + unitField e (q.links 1) -
      unitField e (q.links 2) - unitField e (q.links 3) := rfl
  rw [h2]
  ring

/-- `K_0 = curl* curl`: the quadratic form of `curlKern` is `‖curl A‖²` (note, Definition 4.1, with
the Core's `curlSq`). -/
theorem curlKern_quad (A : Link ℤ →₀ ℝ) : Kern.quad curlKern A = curlSq A := by
  classical
  unfold curlSq Kern.quad curlKern
  have hsub : ∀ e ∈ A.support, plaqAround {e} ⊆ plaqAround A.support := by
    intro e he q hq
    obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hq).2
    exact mem_plaqAround_of ⟨k, by rw [Finset.mem_singleton.1 hk]; exact he⟩
  have hinner : ∀ e ∈ A.support, ∀ e' : Link ℤ,
      ∑ q ∈ plaqAround {e}, curl (unitField e) q * curl (unitField e') q =
        ∑ q ∈ plaqAround A.support, curl (unitField e) q * curl (unitField e') q := by
    intro e he e'
    refine Finset.sum_subset (hsub e he) fun q _ hq => ?_
    rw [curl_unitField_eq_zero hq, zero_mul]
  calc ∑ e ∈ A.support, ∑ e' ∈ A.support,
        A e * (∑ q ∈ plaqAround {e}, curl (unitField e) q * curl (unitField e') q) * A e'
      = ∑ e ∈ A.support, ∑ e' ∈ A.support, ∑ q ∈ plaqAround A.support,
          (A e * curl (unitField e) q) * (A e' * curl (unitField e') q) := by
        refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun e' _ => ?_
        rw [hinner e he e', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ e ∈ A.support, ∑ q ∈ plaqAround A.support, ∑ e' ∈ A.support,
          (A e * curl (unitField e) q) * (A e' * curl (unitField e') q) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q ∈ plaqAround A.support, ∑ e ∈ A.support, ∑ e' ∈ A.support,
          (A e * curl (unitField e) q) * (A e' * curl (unitField e') q) := Finset.sum_comm
    _ = ∑ q ∈ plaqAround A.support, curl (⇑A) q ^ 2 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [curl_eq_sum_unitField A q, sq, Finset.sum_mul_sum]

/-! ## The class (e.class) -/

/-- The class (e.class) of the note (Definition 4.1, note:637-641): `K` is a quadratic form, that is a
**symmetric** kernel, invariant under the translations, with `‖K‖_ν ≤ η⁻¹` and
`η‖curl A‖² ≤ ⟨A,KA⟩ ≤ η⁻¹‖curl A‖²` for all finitely supported `A`. Symmetry is part of the class:
the quadratic tests do not see a skew part, but `Γ = M⁻¹` and `J` do (counterexample to
4.9 with a translation invariant skew `S`). -/
def InClass (η ν : ℝ) (K : Kern) : Prop :=
  K.IsSymm ∧ K.TransInv ∧ K.wnorm ν ≤ ENNReal.ofReal η⁻¹ ∧
    ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A ∧ K.quad A ≤ η⁻¹ * curlSq A

theorem InClass.isSymm {η ν : ℝ} {K : Kern} (h : InClass η ν K) : K.IsSymm := h.1

theorem InClass.transInv {η ν : ℝ} {K : Kern} (h : InClass η ν K) : K.TransInv := h.2.1

theorem InClass.wnorm_le {η ν : ℝ} {K : Kern} (h : InClass η ν K) :
    K.wnorm ν ≤ ENNReal.ofReal η⁻¹ := h.2.2.1

theorem InClass.quad_bounds {η ν : ℝ} {K : Kern} (h : InClass η ν K) (A : Link ℤ →₀ ℝ) :
    η * curlSq A ≤ K.quad A ∧ K.quad A ≤ η⁻¹ * curlSq A := h.2.2.2 A

/-! ## `K_0` is in the class (inhabitation of (e.class)) -/

/-- `K_0(e,e')` as a sum over all plaquettes. -/
theorem curlKern_eq_tsum (e e' : Link ℤ) :
    curlKern e e' = ∑' q : Plaq ℤ, curl (unitField e) q * curl (unitField e') q := by
  rw [tsum_eq_sum (s := plaqAround {e})]
  · rfl
  · intro q hq
    rw [curl_unitField_eq_zero hq, zero_mul]

theorem curlKern_isSymm : curlKern.IsSymm := by
  intro e e'
  rw [curlKern_eq_tsum, curlKern_eq_tsum]
  exact tsum_congr fun q => mul_comm _ _

/-- The curl of a unit field is invariant under the translations. -/
theorem curl_unitField_translate (v : Pt ℤ) (e : Link ℤ) (q : Plaq ℤ) :
    curl (unitField (e.1 + v, e.2)) (q.1 + v, q.2) = curl (unitField e) q := by
  have key : ∀ (y : Pt ℤ) (i : Dir), unitField (e.1 + v, e.2) (y + v, i) = unitField e (y, i) := by
    intro y i
    obtain ⟨x, j⟩ := e
    simp only [unitField_apply, Prod.mk.injEq, add_left_inj]
  simp only [curl]
  rw [← key q.1, ← key (q.1 + unit q.2.1.1), ← key (q.1 + unit q.2.1.2), ← key q.1,
    add_right_comm q.1 v, add_right_comm q.1 v]

theorem curlKern_transInv : curlKern.TransInv := by
  intro v e e'
  rw [curlKern_eq_tsum, curlKern_eq_tsum]
  let σ : Plaq ℤ ≃ Plaq ℤ :=
    { toFun := fun q => (q.1 + v, q.2), invFun := fun q => (q.1 - v, q.2)
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  rw [← σ.tsum_eq]
  exact tsum_congr fun q => by
    simp only [σ, Equiv.coe_fn_mk, curl_unitField_translate]

/-- The distance of links is symmetric. -/
theorem ldist_comm (e e' : Link ℤ) : ldist e e' = ldist e' e := by
  unfold ldist pdist
  congr 1
  funext i
  show Int.natAbs (e.1 i - e'.1 i) = Int.natAbs (e'.1 i - e.1 i)
  rw [← Int.natAbs_neg, neg_sub]


/-- The triangle inequality for the distance of points of `ℤ⁴`. -/
theorem pdist_triangle (x y z : Pt ℤ) : pdist x z ≤ pdist x y + pdist y z := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  show Int.natAbs (x i - z i) ≤ _
  have h1 : Int.natAbs (x i - y i) ≤ Finset.univ.sup fun j => CoordAbs.cabs (x j - y j) :=
    Finset.le_sup (f := fun j => CoordAbs.cabs (x j - y j)) (Finset.mem_univ i)
  have h2 : Int.natAbs (y i - z i) ≤ Finset.univ.sup fun j => CoordAbs.cabs (y j - z j) :=
    Finset.le_sup (f := fun j => CoordAbs.cabs (y j - z j)) (Finset.mem_univ i)
  have h3 : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h3]
  exact (Int.natAbs_add_le _ _).trans (add_le_add h1 h2)

/-- The base points of the links of a plaquette are at distance at most one from its corner. -/
theorem pdist_plaq_link (q : Plaq ℤ) (k : Fin 4) : pdist q.1 (q.links k).1 ≤ 1 := by
  unfold pdist
  refine Finset.sup_le fun c _ => ?_
  show Int.natAbs (q.1 c - (q.links k).1 c) ≤ 1
  fin_cases k <;> simp [Plaq.links, unit, Pi.single_apply] <;> split_ifs <;> simp

/-- Two links of a plaquette are at distance at most two. -/
theorem ldist_plaq_links (q : Plaq ℤ) (k k' : Fin 4) : ldist (q.links k') (q.links k) ≤ 2 := by
  unfold ldist
  have h := pdist_triangle (q.links k').1 q.1 (q.links k).1
  have h1 := pdist_plaq_link q k'
  have h2 := pdist_plaq_link q k
  have h3 : pdist (q.links k').1 q.1 = pdist q.1 (q.links k').1 := ldist_comm (q.links k') (q.1, 0)
  omega

theorem nnnorm_curl_unitField_le (e : Link ℤ) (q : Plaq ℤ) :
    ‖curl (unitField e) q‖₊ ≤ ∑ k : Fin 4, ‖unitField e (q.links k)‖₊ := by
  have h : curl (unitField e) q = unitField e (q.links 0) + unitField e (q.links 1) -
      unitField e (q.links 2) - unitField e (q.links 3) := rfl
  rw [h, Fin.sum_univ_four]
  refine (nnnorm_sub_le _ _).trans ?_
  gcongr
  refine (nnnorm_sub_le _ _).trans ?_
  gcongr
  exact nnnorm_add_le _ _

theorem nnnorm_unitField_le (e x : Link ℤ) : ‖unitField e x‖₊ ≤ 1 := by
  rw [unitField_apply]
  split_ifs <;> simp

theorem tsum_weight_unitField (w : Link ℤ → ℝ≥0∞) (x : Link ℤ) :
    ∑' e', w e' * (‖unitField e' x‖₊ : ℝ≥0∞) = w x := by
  rw [tsum_eq_single x]
  · simp [unitField_apply]
  · intro e' he'
    simp [unitField_apply, Ne.symm he']

/-- The number of plaquettes with a given boundary link is at most `nPlaq`. -/
def nPlaq : ℕ := Fintype.card (Fin 3 × {ij : Dir × Dir // ij.1 < ij.2})

theorem card_plaqAround_single (e : Link ℤ) : (plaqAround {e}).card ≤ nPlaq := by
  unfold plaqAround
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.singleton_biUnion]
  exact Finset.card_image_le.trans (le_of_eq (Finset.card_univ))

/-- The weighted row sums of `K_0`. -/
theorem curlKern_row_le (ν : ℝ) (hν : 0 ≤ ν) (e : Link ℤ) :
    ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖curlKern e e'‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (16 * nPlaq * Real.exp (2 * ν)) := by
  set w : Link ℤ → ℝ≥0∞ := fun e' => ENNReal.ofReal (Real.exp (ν * ldist e e')) with hw
  set a : Plaq ℤ → Link ℤ → ℝ≥0∞ := fun q e' => (‖curl (unitField e') q‖₊ : ℝ≥0∞) with ha
  have hK : ∀ e', (‖curlKern e e'‖₊ : ℝ≥0∞) ≤ ∑ q ∈ plaqAround {e}, a q e * a q e' := by
    intro e'
    calc (‖curlKern e e'‖₊ : ℝ≥0∞)
        ≤ ((∑ q ∈ plaqAround {e}, ‖curl (unitField e) q * curl (unitField e') q‖₊ : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)
      _ = _ := by simp [ha, nnnorm_mul]
  have hq : ∀ q ∈ plaqAround {e}, ∑' e', w e' * a q e' ≤ 4 * ENNReal.ofReal (Real.exp (2 * ν)) := by
    intro q hq
    obtain ⟨k', hk'⟩ := (Finset.mem_filter.1 hq).2
    rw [Finset.mem_singleton] at hk'
    calc ∑' e', w e' * a q e' ≤ ∑' e', ∑ k : Fin 4, w e' * (‖unitField e' (q.links k)‖₊ : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun e' => ?_
          rw [← Finset.mul_sum]
          gcongr
          simp only [ha]
          exact_mod_cast nnnorm_curl_unitField_le e' q
      _ = ∑ k : Fin 4, w (q.links k) := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact Finset.sum_congr rfl fun k _ => tsum_weight_unitField w _
      _ ≤ ∑ _k : Fin 4, ENNReal.ofReal (Real.exp (2 * ν)) := by
          refine Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal ?_
          refine Real.exp_le_exp.2 ?_
          have h2 : (ldist e (q.links k) : ℝ) ≤ 2 := by
            rw [← hk']; exact_mod_cast ldist_plaq_links q k k'
          nlinarith
      _ = 4 * ENNReal.ofReal (Real.exp (2 * ν)) := by simp
  have hqe : ∀ q ∈ plaqAround {e}, a q e ≤ 4 := by
    intro q _
    calc a q e ≤ ((∑ k : Fin 4, ‖unitField e (q.links k)‖₊ : ℝ≥0) : ℝ≥0∞) := by
          simp only [ha]; exact_mod_cast nnnorm_curl_unitField_le e q
      _ ≤ ((∑ _k : Fin 4, (1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast Finset.sum_le_sum fun k _ => nnnorm_unitField_le e (q.links k)
      _ = 4 := by simp
  calc ∑' e', w e' * (‖curlKern e e'‖₊ : ℝ≥0∞)
      ≤ ∑' e', ∑ q ∈ plaqAround {e}, a q e * (w e' * a q e') := by
        refine ENNReal.tsum_le_tsum fun e' => ?_
        calc w e' * (‖curlKern e e'‖₊ : ℝ≥0∞) ≤ w e' * ∑ q ∈ plaqAround {e}, a q e * a q e' := by
              gcongr; exact hK e'
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ q ∈ plaqAround {e}, a q e * ∑' e', w e' * a q e' := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun q _ => ENNReal.tsum_mul_left
    _ ≤ ∑ _q ∈ plaqAround {e}, 4 * (4 * ENNReal.ofReal (Real.exp (2 * ν))) :=
        Finset.sum_le_sum fun q hq' => mul_le_mul' (hqe q hq') (hq q hq')
    _ ≤ ∑ _q ∈ Finset.range nPlaq, 4 * (4 * ENNReal.ofReal (Real.exp (2 * ν))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range]
        exact nsmul_le_nsmul_left zero_le (card_plaqAround_single e)
    _ = ENNReal.ofReal (16 * nPlaq * Real.exp (2 * ν)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_natCast]
        rw [show (16 : ℝ) = (16 : ℕ) by norm_num, ENNReal.ofReal_natCast]
        push_cast
        ring

/-- `‖K_0‖_ν ≤ 16 nPlaq e^{2ν}` for `ν ≥ 0`. -/
theorem curlKern_wnorm_le (ν : ℝ) (hν : 0 ≤ ν) :
    curlKern.wnorm ν ≤ ENNReal.ofReal (16 * nPlaq * Real.exp (2 * ν)) := by
  unfold Kern.wnorm
  refine iSup_le fun e => max_le (curlKern_row_le ν hν e) ?_
  calc ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖curlKern e' e‖₊ : ℝ≥0∞)
      = ∑' e', ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖curlKern e e'‖₊ : ℝ≥0∞) := by
        refine tsum_congr fun e' => ?_
        rw [ldist_comm e' e, curlKern_isSymm e' e]
    _ ≤ _ := curlKern_row_le ν hν e

/-- The constant `η = e^{-2ν}/(16 nPlaq)` for which `K_0` is in the class (e.class). -/
noncomputable def etaK0 (ν : ℝ) : ℝ := Real.exp (-(2 * ν)) / (16 * nPlaq)

theorem nPlaq_pos : (0 : ℝ) < nPlaq := by
  have : 0 < nPlaq := by unfold nPlaq; decide
  exact_mod_cast this

theorem etaK0_pos (ν : ℝ) : 0 < etaK0 ν := by
  have := nPlaq_pos
  unfold etaK0
  positivity

theorem etaK0_le_one (ν : ℝ) (hν : 0 ≤ ν) : etaK0 ν ≤ 1 := by
  have := nPlaq_pos
  unfold etaK0
  rw [div_le_one (by positivity)]
  have h1 : Real.exp (-(2 * ν)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : (1 : ℝ) ≤ nPlaq := by
    have : 1 ≤ nPlaq := by unfold nPlaq; decide
    exact_mod_cast this
  nlinarith

/-- **`K_0 = curl* curl` is in the class (e.class)** for every rate `ν ≥ 0`, with
`η = etaK0 ν = e^{-2ν}/(16 nPlaq)`. -/
theorem curlKern_inClass (ν : ℝ) (hν : 0 ≤ ν) : InClass (etaK0 ν) ν curlKern := by
  have hη := etaK0_pos ν
  have hη1 := etaK0_le_one ν hν
  have hinv : (etaK0 ν)⁻¹ = 16 * nPlaq * Real.exp (2 * ν) := by
    rw [etaK0, inv_div, Real.exp_neg, div_inv_eq_mul]
  refine ⟨curlKern_isSymm, curlKern_transInv, ?_, fun A => ?_⟩
  · rw [hinv]; exact curlKern_wnorm_le ν hν
  · rw [curlKern_quad]
    have h0 : 0 ≤ curlSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 1 ≤ (etaK0 ν)⁻¹ := one_le_inv₀ hη |>.2 hη1
    constructor <;> nlinarith

end YMFlow
