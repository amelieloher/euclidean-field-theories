module

public import SigmaModel.Statements.Count.NearParts
public import SigmaModel.Proofs.Exp.LogTuples.Envelope
public import SigmaModel.Proofs.Tools.JetLe.Transport
public import SigmaModel.Proofs.Count.RawKept.Products
public import SigmaModel.Proofs.Count.RawKept.Geometry

/-! The retained smooth tuples in the comparison at L7073–L7078. -/

public section

namespace SigmaModel.CountRawKept

open Finset Bg.Polymer
open scoped Classical

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {T : Periods G} {u : ℝ}

/-- For a tuple with common geometric tests, the smooth summand is a scalar times a product
of individual selection weights. A jet budget for the differences therefore controls it. -/
theorem smoothSummand_near (S : Selections ℂ n G Λ)
    (w : Finset Λ → Config G n → ℂ) (c : Tuple (Finset Λ))
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (hu : 0 < u) (B : ℝ) (hB : 1 ≤ B) :
    let K := max 1 (‖(S.tupleAnchor c o : ℂ) *
      ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : ℂ)‖ *
      ((((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial * (1 + B)) ^
        (c.1 + 1)))
    1 ≤ K ∧ ∀ τ : ℝ, 0 ≤ τ →
      ((∀ i, S.IsBase (c.2 i)) → sel c → S.tupleSupp c = P → S.tupleGraphOf T c = E →
        ∀ i, T.JetLe 7 u o E (S.weight (c.2 i)) B ∧
          T.JetLe 7 u o E (w (c.2 i)) B ∧
          T.JetLe 7 u o E (fun q => S.weight (c.2 i) q - w (c.2 i) q) τ) →
      ((∀ i, S.IsBase (c.2 i)) → sel c → S.tupleSupp c = P → S.tupleGraphOf T c = E →
        ∀ i q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
          ∀ m (A : Fin m → G → Skew n),
            ContDiffAt ℝ 7 (fun z => S.weight (c.2 i) (rotateSpins A z q)) 0 ∧
            ContDiffAt ℝ 7 (fun z => w (c.2 i) (rotateSpins A z q)) 0) →
      T.JetLe 7 u o E (fun q => S.smoothSummand T sel o P E c q -
        ({S with weight := w} : Selections ℂ n G Λ).smoothSummand T sel o P E c q)
          (K * τ) := by
  let K := (((7 : ℕ) + 1 : ℝ) ^ (7 + 3 : ℕ) * (7 : ℕ).factorial * (1 + B)) ^
    (c.1 + 1)
  have hprod := (product_jet_difference
    (T := T) (u := u) (o := o) (E := E) (n := n)
    (univ : Finset (Fin (c.1 + 1))) B hB hu).2
  let a : ℂ := (S.tupleAnchor c o : ℂ) *
    ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : ℂ)
  change 1 ≤ max 1 (‖a‖ * K) ∧ _
  refine ⟨le_max_left _ _, ?_⟩
  intro τ hτ hj hs
  by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
      S.tupleGraphOf T c = E
  · have h' : (∀ i, ({S with weight := w} : Selections ℂ n G Λ).IsBase (c.2 i)) ∧
        sel c ∧ ({S with weight := w} : Selections ℂ n G Λ).tupleSupp c = P ∧
        ({S with weight := w} : Selections ℂ n G Λ).tupleGraphOf T c = E := h
    have hd := (hprod (fun i => S.weight (c.2 i)) (fun i => w (c.2 i)) τ hτ
      (fun i _ => hj h.1 h.2.1 h.2.2.1 h.2.2.2 i)
      (fun i _ => hs h.1 h.2.1 h.2.2.1 h.2.2.2 i)).2.2
    have hsm (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
        (m : ℕ) (A : Fin m → G → Skew n) :
        ContDiffAt ℝ 7 (fun z => (∏ i, S.weight (c.2 i) (rotateSpins A z q)) -
          ∏ i, w (c.2 i) (rotateSpins A z q)) 0 := by
      apply ContDiffAt.sub
      · exact contDiffAt_prod fun i _ => (hs h.1 h.2.1 h.2.2.1 h.2.2.2 i q hq m A).1
      · exact contDiffAt_prod fun i _ => (hs h.1 h.2.1 h.2.2.1 h.2.2.2 i q hq m A).2
    have hd' : T.JetLe 7 u o E (fun q => (∏ i, S.weight (c.2 i) q) -
        ∏ i, w (c.2 i) q) (K * τ) := by
      simpa only [K, Finset.card_univ, Fintype.card_fin] using hd
    have hf := Tools.jetLe_const_mul a hd' hsm
    have he : (fun q => S.smoothSummand T sel o P E c q -
        ({S with weight := w} : Selections ℂ n G Λ).smoothSummand T sel o P E c q) =
        fun q => a * ((∏ i, S.weight (c.2 i) q) - ∏ i, w (c.2 i) q) := by
      funext q
      simp only [Selections.smoothSummand, ite_eq_left h, ite_eq_left h', Selections.tupleWeight]
      rw [show ({S with weight := w} : Selections ℂ n G Λ).tupleAnchor c o =
        S.tupleAnchor c o from rfl,
        show ({S with weight := w} : Selections ℂ n G Λ).support = S.support from rfl]
      dsimp [a]
      ring
    rw [he]
    apply Tools.jetLe_mono hf
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hτ
  · have h' : ¬ ((∀ i, ({S with weight := w} : Selections ℂ n G Λ).IsBase (c.2 i)) ∧
        sel c ∧ ({S with weight := w} : Selections ℂ n G Λ).tupleSupp c = P ∧
        ({S with weight := w} : Selections ℂ n G Λ).tupleGraphOf T c = E) := h
    simp only [Selections.smoothSummand, ite_eq_right h, ite_eq_right h', sub_self]
    exact Tools.jetLe_mono Tools.jetLe_zero (by positivity)

/-- Only selections whose labels lie in the local list can contribute to a tuple with
support inside that list's enclosing region. -/
theorem smoothSummand_zero_outside (S : Selections ℂ n G Λ)
    (c : Tuple (Finset Λ)) (sel : Tuple (Finset Λ) → Prop)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (ls : Finset Λ)
    (h : ∀ C, S.IsBase C → S.support C ⊆ P → C ⊆ ls)
    (hc : ¬ ∀ i, c.2 i ⊆ ls) :
    S.smoothSummand T sel o P E c = 0 := by
  classical
  have hn : ¬ ((∀ i, S.IsBase (c.2 i)) ∧ sel c ∧
      S.tupleSupp c = P ∧ S.tupleGraphOf T c = E) := by
    intro hh
    apply hc
    intro i
    exact h _ (hh.1 i) (hh.2.2.1 ▸ ExpLogTuples.support_subset_tuple c i)
  funext q
  simp [Selections.smoothSummand, hn]

/-- Regroup the retained smooth coefficient into a finite sum, when all valid selection
labels fitting the given support are in the local list. -/
theorem smoothPart_finite (S : Selections ℂ n G Λ)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (ls : Finset Λ) (A : ℕ)
    (h : ∀ C, S.IsBase C → S.support C ⊆ P → C ⊆ ls) :
    let cs := (finite_tuples ls.powerset A).toFinset
    ∀ q, S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q =
      if ∀ e ∈ E, ‖T.diff q e‖ < 4 * u then
        -∑ c ∈ cs, S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q
      else 0 := by
  classical
  intro cs q
  unfold Selections.smoothPart
  by_cases hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · rw [ite_eq_left hq, ite_eq_left hq]
    congr 1
    apply tsum_eq_sum
    intro c hc
    by_cases ha : c.1 + 1 ≤ A
    · have hbad : ¬ ∀ i, c.2 i ⊆ ls := by
        intro hh
        apply hc
        simp only [cs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_powerset]
        exact ⟨ha, hh⟩
      rw [smoothSummand_zero_outside S c _ o P E ls h hbad]
      rfl
    · simp [Selections.smoothSummand, ha]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- At bounded tuple length the scalar Mayer coefficients have a common bound,
since only finitely many incompatibility graphs can occur. -/
theorem tuple_coeff_bound (A : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {G Λ : Type} [AddCommGroup G] {n : ℕ}
      (S : Selections ℂ n G Λ) (T : Periods G) (u : ℝ) (_hS : S.IsLocal T u)
      (c : Tuple (Finset Λ)) (o : G), c.1 + 1 ≤ A →
      ‖(S.tupleAnchor c o : ℂ) *
        ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : ℂ)‖ ≤ K := by
  classical
  let I := Σ k : Fin A, SimpleGraph (Fin (k.val + 1))
  obtain ⟨K, hK⟩ := Finite.exists_le
    (fun p : I => |((p.1.val + 1).factorial : ℝ)⁻¹ * ursell p.2|)
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro G Λ _ n S T u hS c o hc
  have hA := ExpLogTuples.tupleAnchor_bounds hS c o
  let p : I := ⟨⟨c.1, by omega⟩, tupleGraph S.support c⟩
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hA.2).trans
    ((hK p).trans (le_max_right _ _))

/-- The finite grouping transfers a uniform retained-tuple difference budget
to the corresponding smooth coefficient, including the common cutoff. -/
theorem smoothPart_near_finite (S : Selections ℂ n G Λ)
    (w : Finset Λ → Config G n → ℂ) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (ls : Finset Λ) (A : ℕ) (hu : 0 < u) (B : ℝ)
    (h : ∀ C, S.IsBase C → S.support C ⊆ P → C ⊆ ls)
    (hjet : ∀ c, c.1 + 1 ≤ A → (∀ i, c.2 i ⊆ ls) →
      T.JetLe 7 u o E (fun q => S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q -
        ({S with weight := w} : Selections ℂ n G Λ).smoothSummand
          T (fun c => c.1 + 1 ≤ A) o P E c q) B)
    (hs : ∀ c q, c.1 + 1 ≤ A → (∀ i, c.2 i ⊆ ls) →
      (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A' : Fin m → G → Skew n),
        ContDiffAt ℝ 7 (fun z =>
          S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c (rotateSpins A' z q) -
          ({S with weight := w} : Selections ℂ n G Λ).smoothSummand
            T (fun c => c.1 + 1 ≤ A) o P E c (rotateSpins A' z q)) 0) :
    T.JetLe 7 u o E (fun q => S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E q -
      ({S with weight := w} : Selections ℂ n G Λ).smoothPart
        T u (fun c => c.1 + 1 ≤ A) o P E q)
      (((finite_tuples ls.powerset A).toFinset.card : ℝ) * B) := by
  classical
  let S' := {S with weight := w}
  let cs := (finite_tuples ls.powerset A).toFinset
  let f (c : Tuple (Finset Λ)) (q : Config G n) :=
    S.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q -
      S'.smoothSummand T (fun c => c.1 + 1 ≤ A) o P E c q
  have hc (c : Tuple (Finset Λ)) (hc : c ∈ cs) :
      c.1 + 1 ≤ A ∧ ∀ i, c.2 i ⊆ ls := by
    have hh := (finite_tuples ls.powerset A).mem_toFinset.mp hc
    exact ⟨hh.1, fun i => Finset.mem_powerset.mp (hh.2 i)⟩
  have hj := Tools.jetLe_sum (T := T) (u := u) (o := o) (E := E)
    (r := 7) (f := f) cs (b := fun _ => B)
    (fun c hc' => hjet c (hc c hc').1 (hc c hc').2)
    (fun c hc' q hq => hs c q (hc c hc').1 (hc c hc').2 hq)
  have hj' : T.JetLe 7 u o E (fun q => -(∑ c ∈ cs, f c q))
      ((cs.card : ℝ) * B) := by
    obtain ⟨b, hb, hj⟩ := hj
    refine ⟨b, by simpa using hb, ?_⟩
    intro j hj' q hq D hD
    change ‖iteratedFDeriv ℝ j (-(fun z => ∑ c ∈ cs, f c (rotateSpins D z q))) 0 _‖ ≤ _
    rw [iteratedFDeriv_neg_apply, neg_apply, norm_neg]
    exact hj j hj' q hq D hD
  obtain ⟨b, hb, hj'⟩ := hj'
  refine ⟨b, hb, ?_⟩
  intro j hj q hq D hD
  have hfun :
      (fun z : Fin j → ℝ => S.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E
        (rotateSpins D z q) - S'.smoothPart T u (fun c => c.1 + 1 ≤ A) o P E
        (rotateSpins D z q)) =ᶠ[nhds 0]
        (fun z => -(∑ c ∈ cs, f c (rotateSpins D z q))) := by
    filter_upwards [LogSmooth.rotate_good hu q hq j D] with z hz
    have hp : ∀ C, S'.IsBase C → S'.support C ⊆ P → C ⊆ ls := h
    rw [smoothPart_finite S o P E ls A h, smoothPart_finite S' o P E ls A hp,
      ite_eq_left hz, ite_eq_left hz]
    change _ = -(∑ c ∈ cs, f c (rotateSpins D z q))
    simp only [f, Finset.sum_sub_distrib]
    abel
  rw [(hfun.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hj' j hj q hq D hD

/-- A retained smooth coefficient vanishes unless its anchor belongs to the support
and every bond has both ends in the support. -/
theorem smoothPart_support (S : Selections ℂ n G Λ) (hS : S.IsLocal T u)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (h : o ∉ P ∨ ¬ T.sites E ⊆ P) : S.smoothPart T u sel o P E = 0 := by
  classical
  funext q
  have hz (c : Tuple (Finset Λ)) : S.smoothSummand T sel o P E c q = 0 := by
    by_cases hh : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
        S.tupleGraphOf T c = E
    · rcases h with hn | hn
      · simp [Selections.smoothSummand, hh,
          ExpLogTuples.tupleAnchor_zero hS c o (hh.2.2.1.symm ▸ hn)]
      · exact (hn (by rw [← hh.2.2.1, ← hh.2.2.2, LogSmooth.sites_tuple hS])).elim
    · simp [Selections.smoothSummand, hh]
  simp [Selections.smoothPart, hz]

/-- The smoothness of base weights passes to each individual tuple summand on its
common test graph. -/
theorem smoothSummand_smooth_of_weights (S : Selections ℂ n G Λ)
    (hs : ∀ C, S.IsBase C → ∀ q,
      (∀ e ∈ S.graph T C, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ 7 (fun z => S.weight C (rotateSpins A z q)) 0)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (m : ℕ) (A : Fin m → G → Skew n) :
    ContDiffAt ℝ 7 (fun z => S.smoothSummand T sel o P E c (rotateSpins A z q)) 0 := by
  by_cases h : (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧ S.tupleGraphOf T c = E
  · simp only [Selections.smoothSummand, ite_eq_left h, Selections.tupleWeight]
    exact contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_prod fun i _ =>
      hs _ (h.1 i) q (fun e he => hq e (h.2.2.2 ▸
        ExpLogTuples.graph_subset_tuple c i he)) m A))
  · simp only [Selections.smoothSummand, ite_eq_right h]
    exact contDiffAt_const

end SigmaModel.CountRawKept
