module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Families of smooth functions: uniform jets and continuity of jets in a parameter

General lemmas for p.cpt.history/smooth (P2:L1815, L1878). `JetBdd f S` bounds every derivative
of the family `f i` on the set `S i`, uniformly in `i`. `JetCont f T x` says that every
derivative of `f θ` at the point `x` is continuous in `θ` on `T`. Both are stable under
composition and products.
-/

@[expose] public section

open Set Filter
open scoped Topology Nat

namespace SigmaModel.HistoryTrial

variable {E F G ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds of every derivative of the family `f` on the sets `S`. -/
def JetBdd (f : ι → E → F) (S : ι → Set E) : Prop :=
  ∀ k, ∃ C : ℝ, ∀ i, ∀ x ∈ S i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

/-- Every derivative of `f θ` at `x` is continuous in `θ` on `T`. -/
def JetCont (f : ℝ → E → F) (T : Set ℝ) (x : E) : Prop :=
  ∀ k, ContinuousOn (fun θ => iteratedFDeriv ℝ k (f θ) x) T

theorem JetBdd.reindex {f : ι → E → F} {S : ι → Set E} (h : JetBdd f S) (e : κ → ι) :
    JetBdd (fun j => f (e j)) (fun j => S (e j)) := fun k =>
  let ⟨C, hC⟩ := h k
  ⟨C, fun j x hx => hC (e j) x hx⟩

theorem JetBdd.mono {f : ι → E → F} {S S' : ι → Set E} (h : JetBdd f S) (hS : ∀ i, S' i ⊆ S i) :
    JetBdd f S' := fun k =>
  let ⟨C, hC⟩ := h k
  ⟨C, fun i x hx => hC i x (hS i hx)⟩

/-- A bound of the finitely many derivatives up to order `n`. -/
theorem JetBdd.upTo {f : ι → E → F} {S : ι → Set E} (h : JetBdd f S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ i, ∀ x ∈ S i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
  choose C hC using h
  refine ⟨∑ k ∈ Finset.range (n + 1), |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun k hk i x hx => ?_⟩
  refine (hC k i x hx).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

theorem JetBdd.comp {h : ι → F → G} {g : ι → E → F} {U S : ι → Set E} {V T : ι → Set F}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hg : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (g i) (U i))
    (hh : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (h i) (V i)) (hm : ∀ i, MapsTo (g i) (U i) (V i))
    (hSU : ∀ i, S i ⊆ U i) (hST : ∀ i, MapsTo (g i) (S i) (T i))
    (H : JetBdd h T) (K : JetBdd g S) : JetBdd (fun i => h i ∘ g i) S := by
  intro n
  obtain ⟨C, _, hC⟩ := H.upTo n
  obtain ⟨D, hD0, hD⟩ := K.upTo n
  refine ⟨n ! * C * (D + 1) ^ n, fun i x hx => ?_⟩
  have hxU := hSU i hx
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (h i ∘ g i) (U i) := (hh i).comp (hg i) (hm i)
  rw [← iteratedFDerivWithin_of_isOpen n (hU i) hxU]
  refine norm_iteratedFDerivWithin_comp_le (N := (⊤ : ℕ∞)) (hh i) (hg i)
    (by exact_mod_cast le_top) (hV i).uniqueDiffOn (hU i).uniqueDiffOn (hm i) hxU
    (fun k hk => ?_) fun k hk hk' => ?_
  · rw [iteratedFDerivWithin_of_isOpen k (hV i) (hm i hxU)]
    exact hC k hk i _ (hST i hx)
  · rw [iteratedFDerivWithin_of_isOpen k (hU i) hxU]
    refine (hD k hk' i x hx).trans ((le_add_of_nonneg_right zero_le_one).trans ?_)
    exact le_self_pow₀ (by linarith) (by omega)

theorem JetBdd.mul {f g : ι → E → ℝ} {U S : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) (U i))
    (hg : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (g i) (U i))
    (hSU : ∀ i, S i ⊆ U i) (H : JetBdd f S) (K : JetBdd g S) :
    JetBdd (fun i x => f i x * g i x) S := by
  intro n
  obtain ⟨C, hC0, hC⟩ := H.upTo n
  obtain ⟨D, hD0, hD⟩ := K.upTo n
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * C * D, fun i x hx => ?_⟩
  have hxU := hSU i hx
  rw [← iteratedFDerivWithin_of_isOpen n (hU i) hxU]
  refine (norm_iteratedFDerivWithin_mul_le (N := (⊤ : ℕ∞)) (hf i) (hg i) (hU i).uniqueDiffOn
    hxU (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [iteratedFDerivWithin_of_isOpen k (hU i) hxU,
    iteratedFDerivWithin_of_isOpen (n - k) (hU i) hxU]
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC k hk' i x hx) (Nat.cast_nonneg _))
    (hD (n - k) (Nat.sub_le _ _) i x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC0)

theorem jetBdd_const (c : ι → F) (M : ℝ) (hc : ∀ i, ‖c i‖ ≤ M) (S : ι → Set E) :
    JetBdd (fun i _ => c i) S := by
  intro k
  refine ⟨M, fun i x _ => ?_⟩
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
    exact hc i
  · rw [iteratedFDeriv_succ_const]
    simpa using (norm_nonneg (c i)).trans (hc i)

/-- A family which splits into two bounded families is bounded. -/
theorem jetBdd_of_cover {α β : Type*} {f : ι → E → F} {S : ι → Set E} {f₁ : α → E → F}
    {S₁ : α → Set E} {f₂ : β → E → F} {S₂ : β → Set E} (h₁ : JetBdd f₁ S₁) (h₂ : JetBdd f₂ S₂)
    (hc : ∀ i, (∃ a, f i = f₁ a ∧ S i = S₁ a) ∨ ∃ b, f i = f₂ b ∧ S i = S₂ b) :
    JetBdd f S := by
  intro k
  obtain ⟨C, hC⟩ := h₁ k
  obtain ⟨D, hD⟩ := h₂ k
  refine ⟨max C D, fun i x hx => ?_⟩
  rcases hc i with ⟨a, ha, hS⟩ | ⟨b, hb, hS⟩
  · rw [ha]
    exact (hC a x (hS ▸ hx)).trans (le_max_left _ _)
  · rw [hb]
    exact (hD b x (hS ▸ hx)).trans (le_max_right _ _)

/-- Finitely many smooth functions have bounded jets on a compact part of their domain. -/
theorem jetBdd_finite [Finite ι] {f : ι → E → F} {U S : Set E} (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) : JetBdd f (fun _ => S) := by
  intro k
  have h : ∀ i, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
    intro i
    have hc : ContinuousOn (iteratedFDeriv ℝ k (f i)) U :=
      ((hf i).continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).symm
    exact hS.exists_bound_of_continuousOn (hc.mono hSU)
  choose C hC using h
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨M, fun i x hx => (hC i x hx).trans (hM (mem_range_self i))⟩

theorem contDiffOn_listProd {φ : κ → E → ℝ} {U : Set E}
    (hφ : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (φ k) U) (l : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (l.map fun k => φ k x).prod) U := by
  induction l with
  | nil => simpa using contDiffOn_const
  | cons k l ih => simpa using (hφ k).mul ih

/-- Products of bounded length of a bounded family. -/
theorem jetBdd_listProd {φ : κ → E → ℝ} {U S : Set E} (hU : IsOpen U)
    (hφ : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (φ k) U) (hSU : S ⊆ U) (H : JetBdd φ (fun _ => S)) (L : ℕ) :
    JetBdd (fun (l : {l : List κ // l.length ≤ L}) x => (l.1.map fun k => φ k x).prod)
      (fun _ => S) := by
  have h1 : JetBdd (fun (_ : Unit) (_ : E) => (1 : ℝ)) (fun _ => S) :=
    jetBdd_const _ 1 (fun _ => by simp) _
  induction L with
  | zero =>
    refine jetBdd_of_cover h1 h1 fun l => Or.inl ⟨(), ?_, rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp l.2)]
    rfl
  | succ L ih =>
    have h2 : JetBdd (fun (p : κ × {l : List κ // l.length ≤ L}) x =>
        φ p.1 x * (p.2.1.map fun k => φ k x).prod) (fun _ => S) :=
      JetBdd.mul (U := fun _ => U) (fun _ => hU) (fun p => hφ p.1)
        (fun p => contDiffOn_listProd hφ p.2.1) (fun _ => hSU) (H.reindex Prod.fst)
        (ih.reindex Prod.snd)
    refine jetBdd_of_cover h1 h2 fun ⟨l, hl⟩ => ?_
    cases l with
    | nil => exact Or.inl ⟨(), rfl, rfl⟩
    | cons k l =>
      refine Or.inr ⟨(k, ⟨l, Nat.le_of_succ_le_succ hl⟩), ?_, rfl⟩
      funext x
      simp

theorem contDiffOn_listFold {ψ : κ → E → E} {U : Set E}
    (hψ : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (ψ k) U) (hm : ∀ k, MapsTo (ψ k) U U) (l : List κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => l.foldl (fun v k => ψ k v) x) U ∧
      MapsTo (fun x => l.foldl (fun v k => ψ k v) x) U U := by
  induction l with
  | nil => exact ⟨contDiffOn_id, mapsTo_id U⟩
  | cons k l ih => exact ⟨ih.1.comp (hψ k) (hm k), ih.2.comp (hm k)⟩

/-- Compositions of bounded length of a bounded family of self maps. -/
theorem jetBdd_listFold {ψ : κ → E → E} {U S : Set E} (hU : IsOpen U) (hS : IsCompact S)
    (hψ : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (ψ k) U) (hm : ∀ k, MapsTo (ψ k) U U)
    (hmS : ∀ k, MapsTo (ψ k) S S) (hSU : S ⊆ U) (H : JetBdd ψ (fun _ => S)) (L : ℕ) :
    JetBdd (fun (l : {l : List κ // l.length ≤ L}) x => l.1.foldl (fun v k => ψ k v) x)
      (fun _ => S) := by
  have h1 : JetBdd (fun (_ : Unit) (x : E) => x) (fun _ => S) :=
    jetBdd_finite hU hS hSU fun _ => contDiffOn_id
  induction L with
  | zero =>
    refine jetBdd_of_cover h1 h1 fun l => Or.inl ⟨(), ?_, rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp l.2)]
    rfl
  | succ L ih =>
    have h2 : JetBdd (fun (p : κ × {l : List κ // l.length ≤ L}) =>
        (fun x => p.2.1.foldl (fun v k => ψ k v) x) ∘ ψ p.1) (fun _ => S) :=
      JetBdd.comp (U := fun _ => U) (V := fun _ => U) (T := fun _ => S) (fun _ => hU)
        (fun _ => hU) (fun p => hψ p.1) (fun p => (contDiffOn_listFold hψ hm p.2.1).1)
        (fun p => hm p.1) (fun _ => hSU) (fun p => hmS p.1) (ih.reindex Prod.snd)
        (H.reindex Prod.fst)
    refine jetBdd_of_cover h1 h2 fun ⟨l, hl⟩ => ?_
    cases l with
    | nil => exact Or.inl ⟨(), rfl, rfl⟩
    | cons k l => exact Or.inr ⟨(k, ⟨l, Nat.le_of_succ_le_succ hl⟩), rfl, rfl⟩

/-! ### Continuity of jets in a parameter -/

theorem jetCont_const (g : E → F) (T : Set ℝ) (x : E) : JetCont (fun _ => g) T x :=
  fun _ => continuousOn_const

theorem JetCont.value {f : ℝ → E → F} {T : Set ℝ} {x : E} (H : JetCont f T x) :
    ContinuousOn (fun θ => f θ x) T := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F
    fun i => i.elim0).continuous.comp_continuousOn (H 0)
  exact h.congr fun θ _ => by simp

theorem JetCont.comp {h : ℝ → F → G} {g : ℝ → E → F} {T : Set ℝ} {x : E} {U : Set E}
    {V : Set F} (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U)
    (hg : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (g θ) U)
    (hh : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (h θ) V)
    (hm : ∀ θ ∈ T, MapsTo (g θ) U V) (K : JetCont g T x)
    (H : ∀ k, ContinuousOn (fun θ => iteratedFDeriv ℝ k (h θ) (g θ x)) T) :
    JetCont (fun θ => h θ ∘ g θ) T x := by
  intro n
  have he : EqOn (fun θ => iteratedFDeriv ℝ n (h θ ∘ g θ) x)
      (fun θ => ∑ c : OrderedFinpartition n, c.compAlongOrderedFinpartitionL ℝ E F G
        (iteratedFDeriv ℝ c.length (h θ) (g θ x))
        (fun m => iteratedFDeriv ℝ (c.partSize m) (g θ) x)) T := by
    intro θ hθ
    exact iteratedFDeriv_comp (n := (⊤ : ℕ∞)) ((hh θ hθ).contDiffAt (hV.mem_nhds (hm θ hθ hx)))
      ((hg θ hθ).contDiffAt (hU.mem_nhds hx)) (by exact_mod_cast le_top)
  refine ContinuousOn.congr ?_ he
  refine continuousOn_finsetSum _ fun c _ => ?_
  have h1 : ContinuousOn (fun θ => c.compAlongOrderedFinpartitionL ℝ E F G
      (iteratedFDeriv ℝ c.length (h θ) (g θ x))) T :=
    (c.compAlongOrderedFinpartitionL ℝ E F G).continuous.comp_continuousOn (H c.length)
  have h2 : ContinuousOn (fun θ => fun m => iteratedFDeriv ℝ (c.partSize m) (g θ) x) T :=
    continuousOn_pi.mpr fun m => K (c.partSize m)
  exact h1.eval h2

theorem JetCont.prodMk {f : ℝ → E → F} {g : ℝ → E → G} {T : Set ℝ} {x : E} {U : Set E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (f θ) U)
    (hg : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (g θ) U) (H : JetCont f T x) (K : JetCont g T x) :
    JetCont (fun θ y => (f θ y, g θ y)) T x := by
  intro n
  have he : EqOn (fun θ => iteratedFDeriv ℝ n (fun y => (f θ y, g θ y)) x)
      (fun θ => ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G
        (iteratedFDeriv ℝ n (f θ) x, iteratedFDeriv ℝ n (g θ) x)) T := by
    intro θ hθ
    exact iteratedFDeriv_prodMk (n := (⊤ : ℕ∞)) ((hf θ hθ).contDiffAt (hU.mem_nhds hx))
      ((hg θ hθ).contDiffAt (hU.mem_nhds hx)) (by exact_mod_cast le_top)
  refine ContinuousOn.congr ?_ he
  exact (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G).continuous.comp_continuousOn
    ((H n).prodMk (K n))

theorem JetCont.mul {f g : ℝ → E → ℝ} {T : Set ℝ} {x : E} {U : Set E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (f θ) U)
    (hg : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (g θ) U) (H : JetCont f T x) (K : JetCont g T x) :
    JetCont (fun θ y => f θ y * g θ y) T x := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have hp := JetCont.prodMk hU hx hf hg H K
  have hd : ∀ k, ContinuousOn (fun θ =>
      iteratedFDeriv ℝ k (fun p : ℝ × ℝ => p.1 * p.2) (f θ x, g θ x)) T := fun k =>
    (hm.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).comp_continuousOn hp.value
  exact JetCont.comp (h := fun _ p => p.1 * p.2) (g := fun θ y => (f θ y, g θ y)) (V := univ)
    hU isOpen_univ hx (fun θ hθ => (hf θ hθ).prodMk (hg θ hθ)) (fun _ _ => hm.contDiffOn)
    (fun _ _ => mapsTo_univ _ _) hp hd

theorem jetCont_listProd {φ : κ → ℝ → E → ℝ} {T : Set ℝ} {x : E} {U : Set E} (hU : IsOpen U)
    (hx : x ∈ U) (l : List κ) (hφ : ∀ k, ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (φ k θ) U)
    (H : ∀ k ∈ l, JetCont (φ k) T x) :
    JetCont (fun θ y => (l.map fun k => φ k θ y).prod) T x := by
  induction l with
  | nil => exact jetCont_const (fun _ => 1) T x
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact JetCont.mul hU hx (hφ k)
      (fun θ hθ => contDiffOn_listProd (fun j => hφ j θ hθ) l)
      (H k List.mem_cons_self) (ih fun j hj => H j (List.mem_cons_of_mem _ hj))

end SigmaModel.HistoryTrial
