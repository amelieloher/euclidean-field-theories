module

public import YMFlow.M2.Proofs.Completion.Mat
public import YMFlow.Paper.Defs.S6
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor12

/-!
# The terms of the local action of l.completion

For a form `𝓕` in plaquette fields and plaquettes `p_1, …, p_l` the term (06:436)
`t(U) = (1/l!) 𝓕(p_1,…,p_l)(pr_{p_1}(U), …, pr_{p_l}(U))`, `pr_p(U) = pr(hol(loop p, U))`, a function of
the links of the loops (`termLinks`).
* `term_gauge`: gauge invariance (`𝓕` invariant under conjugation);
* `term_smooth`, `derivX_term_bound`: smoothness and the bound of the derivatives at every field;
* `derivForm_term_lt`, `derivForm_term_top`: the derivative forms at the flat field.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow
open scoped ContDiff Matrix.Norms.L2Operator

variable {N l : ℕ}

/-- `pr_p(U)`, the projection of the holonomy of the loop of `p` (06:434). -/
def prLoop (p : Plaq ℤ) (U : Field ℤ (SU N)) : Lie N := prL ((wordHol (loop p) U : SU N) : Lib.SUChart.Mat N)

/-- The multilinear map `(1/l!) 𝓕(p_1, …, p_l)`. -/
def termM (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  ((l.factorial : ℝ))⁻¹ • 𝓕 ps

/-- The term `(1/l!) 𝓕(p_1,…,p_l)(pr_{p_1}(U), …, pr_{p_l}(U))` (06:436). -/
def term (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (U : Field ℤ (SU N)) : ℝ :=
  termM 𝓕 ps (fun i => prLoop (ps i) U)

/-- The links of the loops of `p_1, …, p_l`. -/
def termLinks (ps : Fin l → Plaq ℤ) : Finset (Link ℤ) :=
  Finset.univ.biUnion fun i => wordLinks (loop (ps i))

theorem mem_termLinks {ps : Fin l → Plaq ℤ} {i : Fin l} {e : Link ℤ} (he : e ∈ wordLinks (loop (ps i))) :
    e ∈ termLinks ps :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩

theorem term_dep (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) :
    DependsOn (term 𝓕 ps) (termLinks ps : Set (Link ℤ)) := by
  intro U U' h
  unfold term prLoop
  congr 2
  funext i
  rw [wordHol_congr (loop (ps i)) (fun e he => h e (Finset.mem_coe.2 (mem_termLinks he)))]

theorem prLoop_gauge (g : Gauge ℤ N) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    prLoop p (gaugeAct g U) = adSU (g 0) (prLoop p U) := by
  unfold prLoop
  rw [wordHol_loop_gauge]
  exact prL_conj (g 0) _

theorem term_gauge (𝓕 : PForm N l) (h𝓕 : 𝓕.ConjInv) (ps : Fin l → Plaq ℤ) :
    GaugeInv (term 𝓕 ps) := by
  intro g U
  simp only [term, termM, prLoop_gauge, smul_apply]
  rw [h𝓕 (g 0) ps (fun i => prLoop (ps i) U)]

/-! ## The chart -/

/-- `pr_p(exp(a) U)` as a function of the variables `a` of the chart. -/
def loopF (p : Plaq ℤ) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) : (X → Lie N) → Lie N :=
  fun a => prL ((((loop p).map fun s => facF s U X).map fun g => g a).prod)

theorem prLoop_expMul (p : Plaq ℤ) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) (a : X → Lie N) :
    prLoop p (expMul (extendZero X a) U) = loopF p U X a := by
  unfold prLoop loopF
  rw [coe_wordHol_expMul, List.map_map]
  rfl

theorem chart_term (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    chart (term 𝓕 ps) X U = fun a => termM 𝓕 ps (fun i => loopF (ps i) U X a) := by
  funext a
  simp only [chart, term, prLoop_expMul]

theorem contDiff_loopF (p : Plaq ℤ) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) :
    ContDiff ℝ ∞ (loopF p U X) := by
  refine prL.contDiff.comp (contDiff_listProd _ fun g hg => ?_)
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hg
  exact contDiff_facF s U X

theorem contDiff_chart_term (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) : ContDiff ℝ ∞ (chart (term 𝓕 ps) X U) := by
  rw [chart_term]
  exact contDiff_mlComp _ fun i => contDiff_loopF (ps i) U X

theorem term_smooth (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (term 𝓕 ps) X := fun U =>
  (contDiff_chart_term 𝓕 ps X U).contDiffAt

/-! ## Bounds at every field -/

theorem loopF_bound (p : Plaq ℤ) (U : Field ℤ (SU N)) (X : Finset (Link ℤ)) (j a : ℕ) (ha : a ≤ j) :
    ‖iteratedFDeriv ℝ a (loopF p U X) 0‖ ≤
      ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ * ((loop p).length * Kc N j) ^ a := by
  have hP : ContDiff ℝ ∞ (fun x => ((((loop p).map fun s => facF s U X).map fun g => g x).prod)) :=
    contDiff_listProd _ fun g hg => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hg
      exact contDiff_facF s U X
  have h1 := (prL : Lib.SUChart.Mat N →L[ℝ] Lie N).norm_iteratedFDeriv_comp_left (n := a) (x := 0) hP.contDiffAt
    (by exact_mod_cast le_top)
  have h2 := listProd_bound (E := X → Lie N) norm_one_mat_le (Kc N j) (one_le_Kc N j) j
    ((loop p).map fun s => facF s U X) (fun g hg => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hg
      exact contDiff_facF s U X) (fun g hg b hb => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hg
      exact factor_bound s U X j b hb) a ha
  rw [List.length_map] at h2
  exact h1.trans (by gcongr)

/-- **The bound of the derivatives of a term**, at every field. -/
theorem derivX_term_bound (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ))
    (U : Field ℤ (SU N)) (j i : ℕ) (hi : i ≤ j) :
    ‖derivX (term 𝓕 ps) X U i‖ ≤ ‖termM 𝓕 ps‖ * ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖ ^ l *
      (Kc N j * ∑ s, ((loop (ps s)).length : ℝ)) ^ i := by
  unfold derivX
  rw [chart_term]
  have h := ml_bound l (termM 𝓕 ps) (fun s => loopF (ps s) U X) ‖(prL : Lib.SUChart.Mat N →L[ℝ] Lie N)‖
    (fun s => (loop (ps s)).length * Kc N j) i (fun s => contDiff_loopF (ps s) U X) (ContinuousLinearMap.opNorm_nonneg _)
    (fun s => by have := one_le_Kc N j; positivity)
    (fun s a ha => loopF_bound (ps s) U X j a (by omega))
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_mul, mul_comm (∑ s, ((loop (ps s)).length : ℝ))]

/-! ## The derivatives at the flat field -/

/-- The derivative of `pr_p(exp(a))` at `a = 0`. -/
def loopL (X : Finset (Link ℤ)) (p : Plaq ℤ) : (X → Lie N) →L[ℝ] Lie N :=
  prL ∘L (((loop p).map fun s => stepT X s).sum)

theorem loopF_one_zero (p : Plaq ℤ) (X : Finset (Link ℤ)) : loopF p (1 : Field ℤ (SU N)) X 0 = 0 := by
  unfold loopF
  have : ∀ g ∈ (((loop p).map fun s => facF s (1 : Field ℤ (SU N)) X).map fun g => g 0), g = 1 := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hg'
    exact facF_one_zero s X
  rw [List.prod_eq_one this, prL_one]

theorem hasFDerivAt_loopF_one (p : Plaq ℤ) (X : Finset (Link ℤ)) :
    HasFDerivAt (loopF p (1 : Field ℤ (SU N)) X) (loopL X p) 0 := by
  have h := hasFDerivAt_listProd ((loop p).map fun s => (facF s (1 : Field ℤ (SU N)) X, stepT X s))
    (fun q hq => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hq
      exact hasFDerivAt_facF_one s X)
    (fun q hq => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hq
      exact facF_one_zero s X)
  have h' : HasFDerivAt (fun a => ((((loop p).map fun s => facF s (1 : Field ℤ (SU N)) X).map
      fun g => g a).prod)) (((loop p).map fun s => stepT X s).sum) 0 := by
    simpa [List.map_map, Function.comp_def] using h
  exact (prL : Lib.SUChart.Mat N →L[ℝ] Lie N).hasFDerivAt.comp 0 h'

theorem clm_listSum_apply {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : List α) (f : α → E →L[ℝ] F) (h : E) :
    ((L.map f).sum) h = (L.map fun x => f x h).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem stepT_apply (X : Finset (Link ℤ)) (s : Step) (h : X → Lie N) :
    stepT X s h = matL (stepSum (fun e => extL X e h) s) := by
  obtain ⟨e, b⟩ := s
  cases b <;> simp [stepT, stepSum]

theorem loopL_apply (X : Finset (Link ℤ)) (p : Plaq ℤ) (h : X → Lie N) :
    loopL X p h = curl (extendZero X h) p := by
  unfold loopL
  rw [ContinuousLinearMap.comp_apply, clm_listSum_apply]
  simp only [stepT_apply]
  have e1 : ((loop p).map fun x => matL (stepSum (fun e => extL X e h) x)).sum =
      matL (wordSum (loop p) (fun e => extL X e h)) := by
    rw [wordSum, map_list_sum, List.map_map]
    rfl
  have e2 : (fun e => extL X e h) = extendZero X h := funext fun e => extL_apply X e h
  rw [e1, prL_matL, e2, wordSum_loop]

theorem derivX_term_one_lt (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ)) (k : ℕ)
    (hk : k < l) : derivX (term 𝓕 ps) X 1 k = 0 := by
  unfold derivX
  rw [chart_term]
  refine ml_vanish l (termM 𝓕 ps) (fun s => loopF (ps s) 1 X) (fun _ => 1)
    (fun s => contDiff_loopF (ps s) 1 X) (fun s j hj => ?_) k (by simpa using hk)
  have : j = 0 := by omega
  subst this
  ext v
  simp [loopF_one_zero]

theorem derivX_term_one_top (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ))
    (v : Fin l → (X → Lie N)) :
    derivX (term 𝓕 ps) X 1 l v =
      ∑ σ : Equiv.Perm (Fin l), termM 𝓕 ps (fun i => curl (extendZero X (v (σ i))) (ps i)) := by
  unfold derivX
  rw [chart_term, ml_top (termM 𝓕 ps) (fun s => loopF (ps s) 1 X) (fun s => loopL X (ps s))
    (fun s => contDiff_loopF (ps s) 1 X) (fun s => loopF_one_zero (ps s) X)
    (fun s => (hasFDerivAt_loopF_one (ps s) X).fderiv)]
  simp only [loopL_apply]

/-! ## The derivative forms at the flat field -/

/-- The field `X` at the link `e` and `0` elsewhere. -/
def atL (e : Link ℤ) (Z : Lie N) : Field ℤ (Lie N) := Pi.single e Z

theorem extendZero_single (X : Finset (Link ℤ)) (e : Link ℤ) (he : e ∈ X) (Z : Lie N) :
    extendZero X (Pi.single (⟨e, he⟩ : X) Z) = atL e Z := by
  funext f
  unfold extendZero atL
  by_cases hf : f ∈ X
  · rw [dif_pos hf]
    by_cases h : f = e
    · subst h
      simp
    · rw [Pi.single_eq_of_ne (fun h' => h (congrArg Subtype.val h')), Pi.single_eq_of_ne h]
  · rw [dif_neg hf, Pi.single_eq_of_ne (by rintro rfl; exact hf he)]

theorem plaq_links_mem (p : Plaq ℤ) (k : Fin 4) : p.links k ∈ wordLinks (loop p) := by
  have h : ∀ s ∈ plaqWord p, s ∈ loop p := fun s hs => by
    simp only [loop, List.mem_append]
    exact Or.inl (Or.inr hs)
  fin_cases k
  · exact mem_wordLinks (s := ((p.1, p.2.1.1), true)) (h _ (by simp [plaqWord]))
  · exact mem_wordLinks (s := ((p.1 + unit p.2.1.1, p.2.1.2), true)) (h _ (by simp [plaqWord]))
  · exact mem_wordLinks (s := ((p.1 + unit p.2.1.2, p.2.1.1), false)) (h _ (by simp [plaqWord]))
  · exact mem_wordLinks (s := ((p.1, p.2.1.2), false)) (h _ (by simp [plaqWord]))

theorem curl_atL_eq_zero (e : Link ℤ) (Z : Lie N) (q : Plaq ℤ) (h : ∀ k, q.links k ≠ e) :
    curl (atL e Z) q = 0 := by
  have hz : ∀ k, atL e Z (q.links k) = 0 := fun k => by
    show (Pi.single e Z : Field ℤ (Lie N)) (q.links k) = 0
    exact Pi.single_eq_of_ne (h k) _
  have h' : curl (atL e Z) q = atL e Z (q.links 0) + atL e Z (q.links 1) -
      atL e Z (q.links 2) - atL e Z (q.links 3) := rfl
  rw [h', hz 0, hz 1, hz 2, hz 3]
  simp

/-- The value of the derivative form of order `l` of a term at the flat field (06:441). -/
def topVal (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (es : Fin l → Link ℤ) (Z : Fin l → Lie N) : ℝ :=
  ∑ σ : Equiv.Perm (Fin l), termM 𝓕 ps (fun i => curl (atL (es (σ i)) (Z (σ i))) (ps i))

theorem derivForm_term_lt (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ)) (k : ℕ)
    (hk : k < l) (es : Fin k → Link ℤ) : derivForm (term 𝓕 ps) X k es = 0 := by
  by_cases h : ∀ i, es i ∈ X
  · ext Z
    rw [Lib.Taylor.derivForm_apply_mem _ _ _ _ h, derivX_term_one_lt 𝓕 ps X k hk]
    rfl
  · exact Lib.Taylor.derivForm_of_not_mem _ _ _ _ h

theorem derivForm_term_top (𝓕 : PForm N l) (ps : Fin l → Plaq ℤ) (X : Finset (Link ℤ))
    (hX : termLinks ps ⊆ X) (es : Fin l → Link ℤ) (Z : Fin l → Lie N) :
    derivForm (term 𝓕 ps) X l es Z = topVal 𝓕 ps es Z := by
  by_cases h : ∀ i, es i ∈ X
  · rw [Lib.Taylor.derivForm_apply_mem _ _ _ _ h, derivX_term_one_top]
    unfold topVal
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    funext i
    rw [extendZero_single]
  · rw [Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    refine (termM 𝓕 ps).map_coord_zero (σ.symm i₀) ?_
    rw [Equiv.apply_symm_apply]
    refine curl_atL_eq_zero _ _ _ fun k hk => hi₀ ?_
    rw [← hk]
    exact hX (mem_termLinks (plaq_links_mem _ k))

end YMFlow.M2.Proofs.Completion
