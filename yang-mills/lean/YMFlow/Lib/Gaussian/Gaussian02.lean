module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Gaussian.Gaussian05

/-!
# YMFlow.Lib.Gaussian.Gaussian02

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.GaugeDiff.Curve`
- `YMFlow.M2.Proofs.HeatOps.Deg`
- `YMFlow.M2.Proofs.ThirdStep.Rows`
- `YMFlow.M2.Proofs.GaugeDiff.Eval`
- `YMFlow.M2.Proofs.Vertices.Conv`
- `YMFlow.M2.Proofs.GaugeDiff.Obs`
- `YMFlow.M2.Proofs.HeatGauss.Kern`
- `YMFlow.M2.Proofs.ThirdStep.Pull`
- `YMFlow.M2.Proofs.GaugeDiff.Term`
- `YMFlow.M2.Proofs.HeatGauss.PartT`
- `YMFlow.M2.Proofs.GaugeDiff.Cover`
- `YMFlow.M2.Proofs.Localisation.Gauss`
- `YMFlow.M2.Proofs.ThirdStep.Dom`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The clauses of `Facts.SU.Stmt` which the proof uses: a radius `c₁` with `LogRadius`, and the
inequalities of `|·|` for products, inverses and exponentials. -/
def SUUsed (N : ℕ) (c₁ : ℝ) : Prop :=
  LogRadius N c₁ ∧ (∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W) ∧
    (∀ V : SU N, absSU V⁻¹ = absSU V) ∧ ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖

theorem exists_suUsed (hSU : _root_.YMFlow.Facts.SU.Stmt N) (hN : 2 ≤ N) : ∃ c₁, SUUsed N c₁ := by
  obtain ⟨hmul, _, hinv, hexp, _, ⟨c₁, hc⟩, _⟩ := hSU hN
  exact ⟨c₁, hc, hmul, hinv, hexp⟩

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow YMFlow.M2
variable {N : ℕ}

theorem heatU_eq {Fi Co : Type} (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j : ℕ) :
    heatU Γ Y j = heatStep Γ Y j (fun i _ => heatU Γ Y i) := by
  rw [heatU]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The tuple of basis vectors `u_{a_1}, …, u_{a_j}`. -/
def bas {j : ℕ} (as : Fin j → LieIdx N) : Fin j → Lie N := fun i => lieBasis N (as i)

theorem coordDerivMax_eq {j : ℕ} (d : (Fin j → Lie N) → ℝ) :
    coordDerivMax d = ⨆ as : Fin j → LieIdx N, ‖d (bas as)‖ₑ := rfl

theorem coordDerivMax_congr {j : ℕ} {d d' : (Fin j → Lie N) → ℝ}
    (h : ∀ as : Fin j → LieIdx N, d (bas as) = d' (bas as)) : coordDerivMax d = coordDerivMax d' := by
  rw [coordDerivMax_eq, coordDerivMax_eq]
  simp_rw [h]

theorem le_coordDerivMax {j : ℕ} (d : (Fin j → Lie N) → ℝ) (as : Fin j → LieIdx N) :
    ‖d (bas as)‖ₑ ≤ coordDerivMax d := by
  rw [coordDerivMax_eq]
  exact le_iSup (fun as : Fin j → LieIdx N => ‖d (bas as)‖ₑ) as

theorem coordDerivMax_le_add {j : ℕ} {d d1 d2 : (Fin j → Lie N) → ℝ} {a1 a2 : ℝ≥0∞}
    (h : ∀ as : Fin j → LieIdx N, ‖d (bas as)‖ₑ ≤ a1 * ‖d1 (bas as)‖ₑ + a2 * ‖d2 (bas as)‖ₑ) :
    coordDerivMax d ≤ a1 * coordDerivMax d1 + a2 * coordDerivMax d2 := by
  rw [coordDerivMax_eq]
  refine iSup_le fun as => (h as).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_right (le_coordDerivMax d1 as) _
  · exact mul_le_mul_right (le_coordDerivMax d2 as) _

/-- `‖d‖_{e,D} ≤ a₁‖d₁‖_{e,D} + a₂‖d₂‖_{e,D}` under the pointwise domination on basis tuples. -/
theorem coefRowNorm_le_add {l' : ℕ} {d d1 d2 : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ}
    {a1 a2 : ℝ≥0∞} (e : Link ℤ) (D : ℝ)
    (h : ∀ (es : Fin l' → Link ℤ) (as : Fin (l' + 1) → LieIdx N),
      ‖d (Fin.cons e es) (bas as)‖ₑ ≤ a1 * ‖d1 (Fin.cons e es) (bas as)‖ₑ +
        a2 * ‖d2 (Fin.cons e es) (bas as)‖ₑ) :
    YMFlow.M2.coefRowNorm d e D ≤ a1 * YMFlow.M2.coefRowNorm d1 e D + a2 * YMFlow.M2.coefRowNorm d2 e D := by
  unfold YMFlow.M2.coefRowNorm
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  refine (mul_le_mul_right (coordDerivMax_le_add (h es)) _).trans_eq ?_
  ring

theorem coefRowNorm_le_smul {l' : ℕ} {d d1 : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ}
    {a : ℝ≥0∞} (e : Link ℤ) (D : ℝ)
    (h : ∀ (es : Fin l' → Link ℤ) (as : Fin (l' + 1) → LieIdx N),
      ‖d (Fin.cons e es) (bas as)‖ₑ ≤ a * ‖d1 (Fin.cons e es) (bas as)‖ₑ) :
    YMFlow.M2.coefRowNorm d e D ≤ a * YMFlow.M2.coefRowNorm d1 e D := by
  have := coefRowNorm_le_add (d2 := d1) (a2 := 0) e D fun es as => by simpa using h es as
  simpa using this

theorem coefRowNorm_le_add3 {l' : ℕ}
    {d d1 d2 d3 : (Fin (l' + 1) → Link ℤ) → (Fin (l' + 1) → Lie N) → ℝ}
    {a1 a2 a3 : ℝ≥0∞} (e : Link ℤ) (D : ℝ)
    (h : ∀ (es : Fin l' → Link ℤ) (as : Fin (l' + 1) → LieIdx N),
      ‖d (Fin.cons e es) (bas as)‖ₑ ≤ a1 * ‖d1 (Fin.cons e es) (bas as)‖ₑ +
        a2 * ‖d2 (Fin.cons e es) (bas as)‖ₑ + a3 * ‖d3 (Fin.cons e es) (bas as)‖ₑ) :
    YMFlow.M2.coefRowNorm d e D ≤ a1 * YMFlow.M2.coefRowNorm d1 e D + a2 * YMFlow.M2.coefRowNorm d2 e D +
      a3 * YMFlow.M2.coefRowNorm d3 e D := by
  unfold YMFlow.M2.coefRowNorm
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun es => ?_
  have hc : coordDerivMax (d (Fin.cons e es)) ≤ a1 * coordDerivMax (d1 (Fin.cons e es)) +
      a2 * coordDerivMax (d2 (Fin.cons e es)) + a3 * coordDerivMax (d3 (Fin.cons e es)) := by
    rw [coordDerivMax_eq]
    refine iSup_le fun as => (h es as).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mul_le_mul_right (le_coordDerivMax _ as) _
    · exact mul_le_mul_right (le_coordDerivMax _ as) _
    · exact mul_le_mul_right (le_coordDerivMax _ as) _
  refine (mul_le_mul_right hc _).trans_eq ?_
  ring

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

theorem eq_zero_of_not_mem_gaugeSupp {A : Link ℤ →₀ Lie N} {φ : Pt ℤ →₀ Lie N} {e : Link ℤ}
    (he : e ∉ gaugeSupp A φ) : A e = 0 ∧ φ e.1 = 0 ∧ φ e.tgt = 0 := by
  classical
  simp only [gaugeSupp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or, not_exists, not_and, Finsupp.mem_support_iff,
    not_not] at he
  obtain ⟨h1, h2⟩ := he
  refine ⟨h1, ?_, ?_⟩
  · by_contra h
    exact (h2 e.1 h e.2).1 rfl
  · by_contra h
    refine (h2 e.tgt h e.2).2 ?_
    simp [Link.tgt]

theorem evalOn_subset {l : ℕ} (F : Form N l) {S U : Finset (Link ℤ)} (hUS : U ⊆ S)
    (B : Field ℤ (Lie N)) (hB : ∀ e ∈ S, e ∉ U → B e = 0) : F.evalOn S B = F.evalOn U B := by
  classical
  unfold Form.evalOn
  symm
  refine Finset.sum_subset ?_ ?_
  · intro es hes
    simp only [Fintype.mem_piFinset] at hes ⊢
    exact fun i => hUS (hes i)
  · intro es hes hnot
    simp only [Fintype.mem_piFinset, not_forall] at hes hnot
    obtain ⟨i, hi⟩ := hnot
    exact (F es).map_coord_zero i (hB _ (hes i) hi)

/-- `evalOn` at two finite sets outside both of which the field vanishes. -/
theorem evalOn_congr_set {l : ℕ} (F : Form N l) {S T : Finset (Link ℤ)} (B : Field ℤ (Lie N))
    (hS : ∀ e ∉ S, B e = 0) (hT : ∀ e ∉ T, B e = 0) : F.evalOn S B = F.evalOn T B := by
  classical
  rw [evalOn_subset F (Finset.inter_subset_left (s₁ := S) (s₂ := T)) B, evalOn_subset F
    (Finset.inter_subset_right (s₁ := S) (s₂ := T)) B]
  · intro e _ he
    exact hS e fun h => he (Finset.mem_inter.2 ⟨h, by assumption⟩)
  · intro e _ he
    exact hT e fun h => he (Finset.mem_inter.2 ⟨by assumption, h⟩)

/-- The restriction of a field to `S`, as a field of finite support. -/
noncomputable def finOf (S : Finset (Link ℤ)) (B : Field ℤ (Lie N)) : Link ℤ →₀ Lie N := by
  classical
  exact Finsupp.onFinset S (fun e => if e ∈ S then B e else 0) (by
    intro e he
    by_contra h
    exact he (if_neg h))

theorem finOf_apply (S : Finset (Link ℤ)) (B : Field ℤ (Lie N)) (e : Link ℤ) :
    finOf S B e = if e ∈ S then B e else 0 := by
  classical
  simp [finOf]

theorem evalOn_eq_evalFin {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    F.evalOn S B = F.evalFin (fun _ => finOf S B) := by
  classical
  unfold Form.evalOn Form.evalFin
  have hsupp : (finOf S B).support ⊆ S := by
    intro e he
    by_contra h
    exact (Finsupp.mem_support_iff.1 he) (by rw [finOf_apply, if_neg h])
  have h1 : ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun i => B (es i)) =
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), F es (fun i => finOf S B (es i)) := by
    refine Finset.sum_congr rfl fun es hes => ?_
    simp only [Fintype.mem_piFinset] at hes
    congr 1
    funext i
    rw [finOf_apply, if_pos (hes i)]
  rw [h1]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro es hes
    simp only [Fintype.mem_piFinset] at hes ⊢
    exact fun i => hsupp (hes i)
  · intro es _ hnot
    simp only [Fintype.mem_piFinset, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    exact (F es).map_coord_zero i (Finsupp.notMem_support_iff.1 hi)

/-- `evalOn` along a family of fields of class `C^k` at `z₀` on `S`. -/
theorem contDiffAt_evalOn {l : ℕ} (F : Form N l) (S : Finset (Link ℤ)) (B : ℝ → Field ℤ (Lie N))
    {z₀ : ℝ} {k : WithTop ℕ∞} (hB : ∀ e ∈ S, ContDiffAt ℝ k (fun z => B z e) z₀) :
    ContDiffAt ℝ k (fun z => F.evalOn S (B z)) z₀ := by
  unfold Form.evalOn
  refine ContDiffAt.sum fun es hes => ?_
  simp only [Fintype.mem_piFinset] at hes
  exact (F es).contDiff.contDiffAt.comp z₀ (contDiffAt_pi.2 fun i => hB _ (hes i))

/-- A form of degree `n` as a continuous multilinear map on the fields on the finite set `T`. -/
noncomputable def evalML {n : ℕ} (G : Form N n) (T : Finset (Link ℤ)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => (T → Lie N)) ℝ :=
  ∑ es : Fin n → T, (G (fun i => (es i : Link ℤ))).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => Lie N) (es i))

theorem evalML_apply {n : ℕ} (G : Form N n) (T : Finset (Link ℤ)) (v : Fin n → T → Lie N) :
    evalML G T v = ∑ es : Fin n → T, G (fun i => (es i : Link ℤ)) (fun i => v i (es i)) := by
  simp [evalML]

theorem sum_piFinset_eq {n : ℕ} (T : Finset (Link ℤ)) (H : (Fin n → Link ℤ) → ℝ) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin n => T), H es = ∑ r : Fin n → T, H (fun i => (r i : Link ℤ)) := by
  classical
  have himg : (Finset.univ : Finset (Fin n → T)).image (fun r i => (r i : Link ℤ)) =
      Fintype.piFinset (fun _ : Fin n => T) := by
    ext es
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨r, rfl⟩ i
      exact (r i).2
    · intro h
      exact ⟨fun i => ⟨es i, h i⟩, rfl⟩
  rw [← himg, Finset.sum_image]
  intro r _ r' _ hr
  funext i
  exact Subtype.ext (congrFun hr i)

theorem evalOn_eq_evalML {n : ℕ} (G : Form N n) (T : Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    G.evalOn T B = evalML G T (fun _ e => B e) := by
  rw [evalML_apply]
  exact sum_piFinset_eq T _

theorem evalFin_eq_evalML {n : ℕ} (G : Form N n) (T : Finset (Link ℤ))
    (Bs : Fin n → (Link ℤ →₀ Lie N)) (h : ∀ i, (Bs i).support ⊆ T) :
    G.evalFin Bs = evalML G T (fun i e => Bs i e) := by
  classical
  rw [evalML_apply, ← sum_piFinset_eq T (fun es => G es (fun i => Bs i (es i)))]
  unfold Form.evalFin
  refine Finset.sum_subset ?_ ?_
  · intro es hes
    simp only [Fintype.mem_piFinset] at hes ⊢
    exact fun i => h i (hes i)
  · intro es _ hnot
    simp only [Fintype.mem_piFinset, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    exact (G es).map_coord_zero i (Finsupp.notMem_support_iff.1 hi)

theorem evalML_perm {n : ℕ} {G : Form N n} (hG : G.IsSymm) (T : Finset (Link ℤ))
    (σ : Equiv.Perm (Fin n)) (v : Fin n → T → Lie N) : evalML G T (v ∘ σ) = evalML G T v := by
  rw [evalML_apply, evalML_apply]
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl T))]
  refine Finset.sum_congr rfl fun es _ => ?_
  have h := hG σ (fun i => (es i : Link ℤ)) (fun i => v i (es i))
  simpa [Equiv.arrowCongr, Function.comp_def] using h

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
variable {N : ℕ} {ε : ℝ} {Fi Co : Type} [DecidableEq Fi] [DecidableEq Co]

/-- The seeds `heatSeed` satisfy the degree and parity bound, for every input. -/
theorem heatSeedDeg_heatSeed (q : ℕ) (g : Co → (Fi ⊕ Co → Lie N) → ℝ) (lu : Lie N → ℝ)
    (G : ℕ → (l : ℕ) → (Fin l → Fi × LieIdx N) → ℝ) : HeatSeedDeg (heatSeed q g lu G) := by
  intro j _ d hd
  funext s
  unfold heatSeed
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

/-- The form `F - F'` on a field. -/
theorem evalOn_sub {l : ℕ} (F F' : Form N l) (S : Finset (Link ℤ)) (B : Field ℤ (Lie N)) :
    (F - F').evalOn S B = F.evalOn S B - F'.evalOn S B := by
  unfold Form.evalOn
  rw [← Finset.sum_sub_distrib]
  rfl

/-- `D^n_z G(β(z)^n)|₀ = n! G(β'(0)^n)` for a family of fields `β` on `S` vanishing at `0`. -/
theorem iteratedDeriv_evalOn {n : ℕ} (hn : 1 ≤ n) (G : Form N n) (S : Finset (Link ℤ))
    (β : ℝ → Field ℤ (Lie N)) (d : Field ℤ (Lie N))
    (hc : ∀ e, ContDiffAt ℝ n (fun z => β z e) 0) (hd : ∀ e, HasDerivAt (fun z => β z e) (d e) 0)
    (h0 : ∀ e, β 0 e = 0) :
    iteratedDeriv n (fun z => G.evalOn S (β z)) 0 = n.factorial * G.evalOn S d := by
  simp only [evalOn_eq_evalML]
  set b : ℝ → (S → Lie N) := fun z e => β z e
  have hb : ContDiffAt ℝ n b 0 := contDiffAt_pi.2 fun e => hc e
  have hb0 : b 0 = 0 := funext fun e => h0 e
  have hbd' : HasDerivAt b (fun (e : S) => d e) 0 := hasDerivAt_pi.2 fun e => hd e
  have hbd : deriv b 0 = fun (e : S) => d e := hbd'.deriv
  have := iteratedDeriv_diag_comp hn (evalML G S) hb hb0
  rw [hbd] at this
  exact this

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MvPolynomial
open YMFlow
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The polynomial of a kernel. -/
def polyK {d : ℕ} (F : (Fin d → σ) → ℝ) : MvPolynomial σ ℝ := ∑ s, C (F s) * ∏ i, X (s i)

/-- The kernel is symmetric. -/
def IsSymK {d : ℕ} (F : (Fin d → σ) → ℝ) : Prop := ∀ (π : Equiv.Perm (Fin d)) s, F (s ∘ π) = F s

omit [DecidableEq σ] in
theorem eval_polyK {d : ℕ} (F : (Fin d → σ) → ℝ) (W : σ → ℝ) :
    eval W (polyK F) = ∑ s, F s * ∏ i, W (s i) := by
  simp [polyK]

omit [DecidableEq σ] in
theorem polyK_zero {d : ℕ} : polyK (0 : (Fin d → σ) → ℝ) = 0 := by simp [polyK]

omit [DecidableEq σ] in
theorem polyK_const_mul {d : ℕ} (c : ℝ) (F : (Fin d → σ) → ℝ) :
    polyK (fun s => c * F s) = C c * polyK F := by
  simp [polyK, Finset.mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem polyK_sum {d : ℕ} {ι : Type} (S : Finset ι) (F : ι → (Fin d → σ) → ℝ) :
    polyK (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, polyK (F i) := by
  simp only [polyK, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq σ] in
theorem eval_zero_polyK {d : ℕ} (hd : 1 ≤ d) (F : (Fin d → σ) → ℝ) : eval 0 (polyK F) = 0 := by
  rw [eval_polyK]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (by simp), mul_zero]

omit [DecidableEq σ] in
theorem totalDegree_polyK {d : ℕ} (F : (Fin d → σ) → ℝ) : (polyK F).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (X (s i) : MvPolynomial σ ℝ).totalDegree ≤ ∑ _i : Fin d, 1 :=
        Finset.sum_le_sum fun i _ => by rw [totalDegree_X]
    _ = d := by simp

/-- The kernel `Sym F`. -/
def symK {d : ℕ} (F : (Fin d → σ) → ℝ) : (Fin d → σ) → ℝ := fun s =>
  (d.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin d), F (s ∘ π)

omit [DecidableEq σ] in
theorem polyK_comp_perm {d : ℕ} (F : (Fin d → σ) → ℝ) (π : Equiv.Perm (Fin d)) :
    polyK (fun s => F (s ∘ π)) = polyK F := by
  unfold polyK
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl σ)) _ _ fun s => ?_
  have e : (Equiv.arrowCongr π.symm (Equiv.refl σ)) s = s ∘ π := by
    ext i; simp [Equiv.arrowCongr_apply]
  rw [e]
  congr 1
  exact (Equiv.prod_comp π (fun i => (X (s i) : MvPolynomial σ ℝ))).symm

omit [DecidableEq σ] in
theorem polyK_symK {d : ℕ} (F : (Fin d → σ) → ℝ) : polyK (symK F) = polyK F := by
  unfold symK
  rw [polyK_const_mul, polyK_sum]
  simp only [polyK_comp_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- The derivative of a product of `n + 1` factors. -/
theorem derivation_prod_fin {A : Type} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A) :
    ∀ (n : ℕ) (f : Fin (n + 1) → A),
      D (∏ j, f j) = ∑ i, (∏ k : Fin n, f (i.succAbove k)) * D (f i)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_succ, Derivation.leibniz, derivation_prod_fin D n, Fin.sum_univ_succ (n := n + 1)]
    simp only [smul_eq_mul, Fin.succAbove_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ, Fin.succ_succAbove_zero]
    simp only [Fin.succ_succAbove_succ]
    ring

omit [Fintype σ] [DecidableEq σ] in
theorem symm_cons {d : ℕ} {F : (Fin (d + 1) → σ) → ℝ} (hF : IsSymK F) (a : σ) :
    IsSymK (fun t : Fin d → σ => F (Fin.cons a t)) := by
  intro π t
  have h : (Fin.cons a (t ∘ π) : Fin (d + 1) → σ) =
      (Fin.cons a t : Fin (d + 1) → σ) ∘ (Equiv.Perm.decomposeFin.symm (0, π)) := by
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · simp
    · simp
  simp only
  rw [h, hF]

omit [Fintype σ] [DecidableEq σ] in
theorem symm_insertNth {d : ℕ} {F : (Fin (d + 1) → σ) → ℝ} (hF : IsSymK F) (i : Fin (d + 1)) (a : σ)
    (t : Fin d → σ) : F (Fin.insertNth i a t) = F (Fin.cons a t) := by
  rw [← Fin.insertNth_comp_cycleRange_symm, hF]

/-- `∂_a polyK F = (d+1) polyK F(a, ·)` for a symmetric kernel of degree `d + 1`. -/
theorem pderiv_polyK {d : ℕ} {F : (Fin (d + 1) → σ) → ℝ} (hF : IsSymK F) (a : σ) :
    pderiv a (polyK F) = C ((d : ℝ) + 1) * polyK (fun t : Fin d → σ => F (Fin.cons a t)) := by
  unfold polyK
  simp only [map_sum, pderiv_C_mul, derivation_prod_fin (pderiv a) d, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ i : Fin (d + 1), ∑ s : Fin (d + 1) → σ,
      (if s i = a then C (F s) * ∏ k : Fin d, (X (s (i.succAbove k)) : MvPolynomial σ ℝ) else 0) =
      ∑ t : Fin d → σ, C (F (Fin.cons a t)) * ∏ k, X (t k) := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => σ) i).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => Finset.sum_ite_eq' _ _ _]
    simp only [Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (Fin.insertNthEquiv (fun _ => σ) i) (a, t) = Fin.insertNth i a t from rfl,
      symm_insertNth hF]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one, Finset.mul_sum]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MvPolynomial
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}

/-- The covariance `Γ(x,y) δ_{αβ}` on the fine slots, `0` if a slot is coarse. -/
def ghat (Γ : Fi → Fi → ℝ) : MSlot Fi Co N → MSlot Fi Co N → ℝ
  | (Sum.inl x, α), (Sum.inl y, β) => if α = β then Γ x y else 0
  | _, _ => 0

/-- `𝔅(f, g) = Σ_{a,b} Γ̂_ab ∂_a f ∂_b g`. -/
def bilP {σ : Type} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℝ) (f g : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ a, ∑ b, C (G a b) * pderiv a f * pderiv b g

omit [DecidableEq Fi] [DecidableEq Co] in
theorem sum_ghat {M : Type} [AddCommMonoid M] (Γ : Fi → Fi → ℝ) (g : MSlot Fi Co N → MSlot Fi Co N → M)
    (h : ∀ a b, ghat Γ a b = 0 → g a b = 0) :
    ∑ a, ∑ b, g a b = ∑ x, ∑ y, ∑ α, g (Sum.inl x, α) (Sum.inl y, α) := by
  have h1 : ∀ c α b, g (Sum.inr c, α) b = 0 := fun c α b => h _ _ (by
    rcases b with ⟨v | v, β⟩ <;> simp [ghat])
  have h2 : ∀ x α c β, g (Sum.inl x, α) (Sum.inr c, β) = 0 := fun x α c β => h _ _ (by simp [ghat])
  have h3 : ∀ x α y β, α ≠ β → g (Sum.inl x, α) (Sum.inl y, β) = 0 := fun x α y β hαβ =>
    h _ _ (by simp [ghat, hαβ])
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, h1, h2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => h3 _ _ _ _ (Ne.symm hβ)) (by simp)]

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem ghat_symm (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (a b : MSlot Fi Co N) :
    ghat Γ a b = ghat Γ b a := by
  rcases a with ⟨x | c, α⟩ <;> rcases b with ⟨y | c', β⟩ <;> simp [ghat, hΓ, eq_comm]

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem isSymK_sym {d : ℕ} (F : MKern Fi Co N d) : IsSymK (MKern.sym F) := by
  intro π s
  unfold MKern.sym
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => by simp [Function.comp_assoc]

/-- `polyK (lap Γ F) = 𝓛 polyK F` for a symmetric kernel. -/
theorem polyK_lap (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) {d : ℕ} {F : MKern Fi Co N (d + 2)}
    (hF : IsSymK F) : polyK (MKern.lap Γ F) = lapP (ghat Γ) (polyK F) := by
  unfold lapP
  have hF' := symm_cons hF
  simp only [pderiv_polyK hF, pderiv_C_mul, pderiv_polyK (hF' _)]
  rw [sum_ghat Γ _ (fun a b h => by simp [h])]
  unfold MKern.lap MKern.trace
  simp only [tsum_fintype, Fintype.sum_prod_type]
  rw [polyK_const_mul, polyK_sum]
  simp only [polyK_sum, polyK_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [ghat, if_true, traceArg]
  rw [hΓ x y]
  simp only [← mul_assoc, ← map_mul]
  congr 2
  push_cast
  ring

omit [DecidableEq Fi] [DecidableEq Co] in
/-- The polynomial of `join` is the product of the polynomials of the factors with a slot fixed. -/
theorem polyK_join (Γ : Fi → Fi → ℝ) {p p' : ℕ} (F : MKern Fi Co N (p + 1))
    (G : MKern Fi Co N (p' + 1)) :
    polyK (MKern.join Γ (rfl : p + p' = p + p') F G) =
      ∑ x, ∑ y, ∑ α, C (Γ x y) * polyK (fun t => F (Fin.cons (Sum.inl x, α) t)) *
        polyK (fun t => G (Fin.cons (Sum.inl y, α) t)) := by
  unfold MKern.join joinTerm
  simp only [tsum_fintype, Fintype.sum_prod_type]
  rw [polyK_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [polyK_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [polyK_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold polyK
  beta_reduce
  rw [mul_assoc, Finset.sum_mul_sum, ← (Fin.appendEquiv p p').sum_comp, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  have hL : splitL (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₁ := by
    funext i; simp [splitL]
  have hR : splitR (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₂ := by
    funext i; simp [splitR]
  rw [hL, hR]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, Fin.prod_univ_add, map_mul]
  ring

/-- `polyK (bilin Γ F G) = 𝔅(polyK F, polyK G)` for symmetric kernels. -/
theorem polyK_bilin (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) {F : MKern Fi Co N (p + 1)}
    {G : MKern Fi Co N (p' + 1)} (hF : IsSymK F) (hG : IsSymK G) :
    polyK (MKern.bilin Γ h F G) = bilP (ghat Γ) (polyK F) (polyK G) := by
  subst h
  unfold MKern.bilin
  rw [polyK_const_mul]
  have e : polyK ((MKern.join Γ (rfl : p + p' = p + p') F G).sym) =
      polyK (MKern.join Γ (rfl : p + p' = p + p') F G) := polyK_symK _
  rw [e, polyK_join]
  unfold bilP
  simp only [pderiv_polyK hF, pderiv_polyK hG]
  rw [sum_ghat Γ _ (fun a b h => by simp [h]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [ghat, if_true]
  simp only [map_mul, map_add, map_natCast, map_one]
  ring

/-- The coordinates `⟨u_α, V_e⟩` of a field on the slots. -/
def coordV {X : Type} (V : X → Lie N) : X × LieIdx N → ℝ := fun a => inner ℝ (lieBasis N a.2) (V a.1)

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem kernEvalT_eq {X : Type} [Fintype X] [DecidableEq X] {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ)
    (V : X → Lie N) : M2.kernEvalT F V = eval (coordV V) (polyK F) := by
  rw [eval_polyK]
  rfl

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem summable_coef {J : Kern} {l : ℕ} (d : (Fin l → Link ℤ) → (Fin l → Lie N) → ℝ)
    (E : Fin l → Link ℤ)
    (h : ∑' fs : Fin l → Link ℤ, ENNReal.ofReal (∏ s, |J (fs s) (E s)|) * coordDerivMax (d fs) ≠ ⊤)
    (α : Fin l → LieIdx N) :
    Summable fun fs : Fin l → Link ℤ => (∏ s, J (fs s) (E s)) * d fs (bas α) := by
  refine Summable.of_enorm (ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun fs => ?_))
  rw [enorm_mul, Real.enorm_eq_ofReal_abs, Finset.abs_prod]
  exact mul_le_mul_right (le_coordDerivMax _ α) _

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

variable {N : ℕ}

/-- The series of (e.invariant) for a family of forms `H` (the function in `GaugeInvUpTo`). -/
noncomputable def invSeries (n : ℕ) (H : (l : ℕ) → Form N l) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) (z : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
    ((H l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
      (H l).evalOn (gaugeSupp A φ) (z • ⇑A))

/-- The Taylor polynomial of order `n` at `0`. -/
noncomputable def taylorPoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (n : ℕ) (b : E) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), (l.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ l g 0 (fun _ => b)

theorem contDiff_taylorPoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (taylorPoly g n) := by
  unfold taylorPoly
  exact ContDiff.sum fun l _ => (contDiff_diag _).const_smul _

/-- The difference of the Taylor polynomial at two points: the constant term cancels. -/
theorem taylorPoly_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (n : ℕ) (b₁ b₂ : E) :
    taylorPoly g n b₁ - taylorPoly g n b₂ = ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      (iteratedFDeriv ℝ l g 0 (fun _ => b₁) - iteratedFDeriv ℝ l g 0 (fun _ => b₂)) := by
  unfold taylorPoly
  have hI : Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [← Finset.sum_sub_distrib, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hI]
  have h0 : iteratedFDeriv ℝ 0 g 0 (fun _ => b₁) = iteratedFDeriv ℝ 0 g 0 (fun _ => b₂) := by
    congr 1
    funext i
    exact i.elim0
  rw [h0, sub_self, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_eq_mul]
  ring

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}

/-- The polynomial of a family of kernels up to the degree `D`. -/
def polyF (P : MFam Fi Co N) (D : ℕ) : MvPolynomial (MSlot Fi Co N) ℝ :=
  ∑ d ∈ Finset.range (D + 1), polyK (P d)

theorem polyEvalT_eq (P : MFam Fi Co N) (D : ℕ) (X : Fi ⊕ Co → Lie N) :
    M2.polyEvalT P D X = eval (coordV X) (polyF P D) := by
  simp only [M2.polyEvalT, polyF, map_sum, kernEvalT_eq]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem totalDegree_polyF (P : MFam Fi Co N) (D : ℕ) : (polyF P D).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d hd => (totalDegree_polyK _).trans (by simp at hd; omega)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem polyK_msym {d : ℕ} (F : MKern Fi Co N d) : polyK (MKern.sym F) = polyK F := polyK_symK F

omit [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem iterate_lapF_eq_zero (Γ : Fi → Fi → ℝ) (Q : MFam Fi Co N) :
    ∀ k d, Q (d + 2 * k) = 0 → ((MFam.lapF Γ)^[k] Q) d = 0
  | 0, d, h => by simpa using h
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply']
    have h' : ((MFam.lapF Γ)^[k] Q) (d + 2) = 0 :=
      iterate_lapF_eq_zero Γ Q k (d + 2) (by rw [show d + 2 + 2 * k = d + 2 * (k + 1) by ring]; exact h)
    funext s
    simp [MFam.lapF, h', MKern.sym, MKern.lap, MKern.trace]

theorem polyK_iterate_lapF (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (Q : MFam Fi Co N) :
    ∀ k d, polyK (((MFam.lapF Γ)^[k] Q) d) = (lapP (ghat Γ))^[k] (polyK (Q (d + 2 * k)))
  | 0, d => by simp
  | k + 1, d => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show polyK (MKern.lap Γ (((MFam.lapF Γ)^[k] Q) (d + 2)).sym) = _
    rw [polyK_lap Γ hΓ (isSymK_sym _), polyK_msym, polyK_iterate_lapF Γ hΓ Q k (d + 2),
      show d + 2 + 2 * k = d + 2 * (k + 1) by ring]

theorem iterate_lapP_smul {σ : Type} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℝ) (t : ℝ) (k : ℕ)
    (p : MvPolynomial σ ℝ) : (lapP (fun a b => t * G a b))^[k] p = C (t ^ k) * (lapP G)^[k] p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have e : ∀ q, lapP (fun a b => t * G a b) q = C t * lapP G q := by
      intro q
      simp only [lapP, Finset.mul_sum, ← mul_assoc, ← map_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf
    rw [e, lapP_C_mul, ← mul_assoc, ← map_mul, pow_succ, mul_comm t]

theorem sum_range_shift {M : Type} [AddCommMonoid M] (f : ℕ → M) (c n : ℕ) (h1 : ∀ m < c, f m = 0)
    (h2 : ∀ m, n ≤ m → f m = 0) :
    ∑ d ∈ Finset.range n, f (d + c) = ∑ d ∈ Finset.range n, f d := by
  have A := Finset.sum_range_add f c n
  have B := Finset.sum_range_add f n c
  rw [Finset.sum_eq_zero fun m hm => h1 m (Finset.mem_range.1 hm), zero_add] at A
  rw [Finset.sum_eq_zero fun m _ => h2 _ (Nat.le_add_right _ _), add_zero, add_comm n c, A] at B
  rw [← B]
  exact Finset.sum_congr rfl fun d _ => by rw [add_comm]

theorem polyK_heat (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (t : ℝ) (P : MFam Fi Co N) (D : ℕ)
    (hP : P.DegLE D) :
    ∑ d ∈ Finset.range (D + 1), polyK (MFam.heat Γ t P d) =
      heatN (fun a b => t * ghat Γ a b) (D + 1) (polyF P D) := by
  have hsym : ∀ n, D < n → P.symF n = 0 := fun n hn => by
    funext s; simp [MFam.symF, hP n hn, MKern.sym]
  have hfin : ∀ d, MFam.heat Γ t P d = fun s => ∑ k ∈ Finset.range (D + 1),
      t ^ k / k.factorial * ((MFam.lapF Γ)^[k] P.symF) d s := by
    intro d
    funext s
    unfold MFam.heat
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [iterate_lapF_eq_zero Γ _ k d (hsym _ (by omega))]
    simp
  simp only [hfin, polyK_sum, polyK_const_mul, polyK_iterate_lapF Γ hΓ]
  rw [Finset.sum_comm]
  unfold heatN
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, iterate_lapP_smul, ← mul_assoc, ← map_mul]
  have e1 : ∀ d, polyK (P.symF (d + 2 * k)) = polyK (P (d + 2 * k)) := fun d => polyK_msym _
  simp only [e1]
  rw [← iterate_lapP_sum]
  congr 1
  · congr 1; ring
  · unfold polyF
    rw [iterate_lapP_sum, iterate_lapP_sum]
    refine sum_range_shift (fun n => (lapP (ghat Γ))^[k] (polyK (P n))) (2 * k) (D + 1) ?_ ?_
    · intro m hm
      exact iterate_lapP_eq_zero _ ((totalDegree_polyK _).trans_lt hm)
    · intro m hm
      simp [hP m (by omega), polyK_zero, iterate_lapP_zero]

/-- `∫ p(V + M x) dN(0, Cov)(x) = (T p)(V)` for the covariance `M Cov Mᵀ`. -/
theorem integral_eval_mulVec {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (Cov : Matrix κ κ ℝ) (hCov : Cov.PosSemidef) (M : Matrix σ κ ℝ) (V : σ → ℝ) (p : MvPolynomial σ ℝ) :
    ∫ x, eval (fun a => V a + (M *ᵥ x.ofLp) a) p ∂(multivariateGaussian 0 Cov) =
      eval V (heatT (fun a b => (M * Cov * Mᵀ) a b) p) := by
  have hS : (M * Cov * Mᵀ).PosSemidef := by
    have h := hCov.mul_mul_conjTranspose_same M
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [← gauss_poly _ hS, ← map_matCLM_multivariateGaussian hCov M,
    integral_map (YMFlow.matCLM M).continuous.aemeasurable (continuous_evA _ _).aestronglyMeasurable]
  rfl

/-- `T_t f(X) = ∫ f(X + M x) dN(0, Cov)` when `M Cov Mᵀ = t Γ̂`. -/
theorem heat_gauss (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (t : ℝ) (P : MFam Fi Co N) (D : ℕ)
    (hP : P.DegLE D) {κ : Type} [Fintype κ] [DecidableEq κ] (Cov : Matrix κ κ ℝ) (hCov : Cov.PosSemidef)
    (M : Matrix (MSlot Fi Co N) κ ℝ) (hM : ∀ a b, (M * Cov * Mᵀ) a b = t * ghat Γ a b)
    (X : Fi ⊕ Co → Lie N) :
    M2.polyEvalT (MFam.heat Γ t P) D X =
      ∫ x, eval (fun a => coordV X a + (M *ᵥ x.ofLp) a) (polyF P D) ∂(multivariateGaussian 0 Cov) := by
  rw [polyEvalT_eq]
  have e1 : polyF (MFam.heat Γ t P) D = heatT (fun a b => (M * Cov * Mᵀ) a b) (polyF P D) := by
    unfold polyF
    rw [polyK_heat Γ hΓ t P D hP, heatN_eq_heatT _ (Nat.succ_le_succ (totalDegree_polyF P D))]
    simp only [hM]
    rfl
  rw [e1, integral_eval_mulVec Cov hCov M]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `t = (x, X)` of `coverForm W.a l` at the links `es`. -/
noncomputable def trm (W : LocalTerms N c Cj) (l : ℕ) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  derivForm (fun U => W.a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es

theorem term_gauge (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) :
    GaugeInv (fun U => W.a t.2 (translate t.1 U)) := by
  intro g U
  have h : translate t.1 (gaugeAct g U) = gaugeAct (fun y => g (y + t.1)) (translate t.1 U) := by
    funext e
    simp only [translate, gaugeAct, Link.tgt]
    rw [add_right_comm e.1 t.1]
  show W.a t.2 (translate t.1 (gaugeAct g U)) = W.a t.2 (translate t.1 U)
  rw [h]
  exact W.gauge t.2 _ _

/-- The derivative of order `u` at `0` of `z ↦ L(v z)` is a continuous linear function of the multilinear
map `L` (it is `L ↦ Ξ L` for `Ξ` the derivative of the curve `z ↦ (L ↦ L(v z))` in the dual), so it commutes
with absolutely convergent sums. Stated for a general normed space `E`. -/
theorem hasSum_iteratedDeriv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {l u : ℕ} (D : ι → ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ) (hD : Summable D)
    (v : ℝ → Fin l → E) (hv : ContDiffAt ℝ u v 0) :
    HasSum (fun t => iteratedDeriv u (fun (z : ℝ) => D t (v z)) 0)
      (iteratedDeriv u (fun (z : ℝ) => (∑' t, D t) (v z)) 0) := by
  set ev : ℝ → (ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ →L[ℝ] ℝ) := fun z =>
    (ContinuousLinearMap.id ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ)).flipMultilinear
      (v z) with hev
  have hc : ContDiffAt ℝ u ev 0 := (ContinuousMultilinearMap.contDiff _).contDiffAt.comp 0 hv
  set Ξ := iteratedDeriv u ev 0
  have key : ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ,
      iteratedDeriv u (fun (z : ℝ) => L (v z)) 0 = Ξ L := by
    intro L
    have h := (ContinuousLinearMap.apply ℝ ℝ L).iteratedFDeriv_comp_left hc (i := u) le_rfl
    have e : (fun z => L (v z)) = (ContinuousLinearMap.apply ℝ ℝ L) ∘ ev := by
      funext z
      simp [hev]
    rw [e, iteratedDeriv_eq_iteratedFDeriv, h]
    simp [Ξ, iteratedDeriv_eq_iteratedFDeriv]
  simp only [key]
  exact Ξ.hasSum hD.hasSum

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem gauss_upper {v V s : ℝ} (hvV : v ≤ V) (hV : 0 < V) (hs : 0 ≤ s) :
    (gaussianReal 0 v.toNNReal).real {y | s ≤ y} ≤ Real.exp (-(s ^ 2 / (2 * V))) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v.toNNReal) (X := fun y => y) s
    (t := s / V) (by positivity) (integrable_exp_mul_gaussianReal (s / V))
  rw [mgf_fun_id_gaussianReal] at h
  refine h.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  simp only [Real.coe_toNNReal', zero_mul, zero_add]
  have h1 : max v 0 * (s / V) ^ 2 / 2 ≤ V * (s / V) ^ 2 / 2 := by
    gcongr; exact max_le hvV hV.le
  have e1 : V * (s / V) ^ 2 / 2 = s ^ 2 / (2 * V) := by field_simp
  have e2 : -(s / V) * s = -(2 * (s ^ 2 / (2 * V))) := by field_simp
  linarith

theorem gauss_lower {v V s : ℝ} (hvV : v ≤ V) (hV : 0 < V) (hs : 0 ≤ s) :
    (gaussianReal 0 v.toNNReal).real {y | y ≤ -s} ≤ Real.exp (-(s ^ 2 / (2 * V))) := by
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v.toNNReal) (X := fun y => y) (-s)
    (t := -(s / V)) (by have : 0 ≤ s / V := by positivity
                        linarith) (integrable_exp_mul_gaussianReal (-(s / V)))
  rw [mgf_fun_id_gaussianReal] at h
  refine h.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  simp only [Real.coe_toNNReal', zero_mul, zero_add]
  have h1 : max v 0 * (-(s / V)) ^ 2 / 2 ≤ V * (-(s / V)) ^ 2 / 2 := by
    gcongr; exact max_le hvV hV.le
  have e1 : V * (-(s / V)) ^ 2 / 2 = s ^ 2 / (2 * V) := by field_simp
  have e2 : -(-(s / V)) * -s = -(2 * (s ^ 2 / (2 * V))) := by field_simp
  linarith

/-- The two-sided Gaussian tail. -/
theorem gauss_tail {v V s : ℝ} (hvV : v ≤ V) (hV : 0 < V) (hs : 0 ≤ s) :
    gaussianReal 0 v.toNNReal {y | s < |y|} ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / (2 * V)))) := by
  have hsub : {y : ℝ | s < |y|} ⊆ {y | s ≤ y} ∪ {y | y ≤ -s} := by
    intro y hy
    rcases lt_abs.1 (show s < |y| from hy) with h | h
    · exact Or.inl h.le
    · exact Or.inr (by simp only [Set.mem_setOf_eq]; linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg
    measureReal_nonneg, two_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add (gauss_upper hvV hV hs) (gauss_lower hvV hV hs))

theorem measurable_coordVec {Ω : Type} [MeasurableSpace Ω] {l : ℕ} {Y : Ω → Field ℤ (Lie N)}
    (hY : Measurable Y) (es : Fin l → Link ℤ) :
    Measurable fun ω => coordVec (Y ω) es := by
  refine (MeasurableEquiv.toLp 2 (Fin l × LieIdx N → ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun p => ?_
  exact (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply (es p.1)).comp hY)

/-- The law of the coordinate `⟨b_a, Z_f⟩`. -/
theorem coord_tail_eq {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Z Γ)
    (f : Link ℤ) (a : LieIdx N) (s : ℝ) :
    P {ω | s < |inner ℝ (lieBasis N a) (Z ω f)|} =
      gaussianReal 0 (Γ (f, a) (f, a)).toNNReal {y | s < |y|} := by
  obtain ⟨hPSD, hmap⟩ := hZ.2 1 ![f]
  have hev := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1 × LieIdx N))) hPSD (i := ((0 : Fin 1), a))
  have hmeas := measurable_coordVec hZ.1 ![f]
  have hS : MeasurableSet {y : ℝ | s < |y|} := measurableSet_lt measurable_const continuous_abs.measurable
  have key : P.map (fun ω => (coordVec (Z ω) ![f]) ((0 : Fin 1), a)) =
      gaussianReal 0 (Γ (f, a) (f, a)).toNNReal := by
    have := hev.map_eq
    rw [← hmap, Measure.map_map (by fun_prop) hmeas] at this
    rw [show (fun ω => (coordVec (Z ω) ![f]) ((0 : Fin 1), a)) =
      (fun x : EuclideanSpace ℝ (Fin 1 × LieIdx N) => x ((0 : Fin 1), a)) ∘
        fun ω => coordVec (Z ω) ![f] from rfl, this]
    simp [covMatGen]
  have hm2 : Measurable (fun ω => (coordVec (Z ω) ![f]) ((0 : Fin 1), a)) :=
    hev.measurable.comp hmeas
  rw [← key, Measure.map_apply hm2 hS]
  rfl

/-- The links within distance `d` of `e`, a box. -/
def box (e : Link ℤ) (d : ℕ) : Finset (Link ℤ) :=
  Fintype.piFinset (fun k : Dir => Finset.Icc (e.1 k - d) (e.1 k + d)) ×ˢ Finset.univ

/-- `e^{-ρL²} ≤ e^{w²/(4ρ)} β^{-w}`. -/
theorem exp_neg_sq_le {ρ β w : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    Real.exp (-(ρ * Real.log β ^ 2)) ≤ Real.exp (w ^ 2 / (4 * ρ)) * β ^ (-w) := by
  rw [Real.rpow_def_of_pos hβ, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : w ^ 2 / (4 * ρ) + Real.log β * -w + ρ * Real.log β ^ 2 =
      ρ * (Real.log β - w / (2 * ρ)) ^ 2 := by field_simp; ring
  have : 0 ≤ ρ * (Real.log β - w / (2 * ρ)) ^ 2 := by positivity
  linarith

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern} {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ}

theorem summable_swap {J : Kern} {B : Field ℤ (Lie N)} {E : Fin 3 → Link ℤ} {Xs : Fin 3 → Lie N}
    (hs : GaussDerivSummable R Γ J B E Xs) :
    Summable fun q : (Fin 3 → Link ℤ) × (Pt ℤ × Finset (Link ℤ)) =>
      gaussDerivTerm R Γ J B E Xs q.2 q.1 :=
  (Equiv.prodComm _ _).summable_iff.2 (hs.of_abs (f := fun p : (Pt ℤ × Finset (Link ℤ)) ×
    (Fin 3 → Link ℤ) => gaussDerivTerm R Γ J B E Xs p.1 p.2))

end YMFlow.Lib.Gaussian
