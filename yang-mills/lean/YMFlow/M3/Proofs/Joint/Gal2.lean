module

public import YMFlow.M3.Proofs.Joint.Gal1
public import YMFlow.M3.Proofs.Joint.Mfd
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, helper: products with kernels of finite columns

The identity, distributivity, the associativity `(FG)H = F(GH)` when `H` has finite columns and `FG` converges
absolutely, and the columns of products of kernels with finite or decaying columns.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {S S' S'' S''' : Type}

/-! ## Labels of kernels with finite rows or columns -/

/-! ## The identity, zero and distributivity -/

theorem adj_neg' (F : TKer N S S') : (-F).adj = -F.adj := by
  funext n s' s
  simp [TKer.adj, Matrix.transpose_neg]

theorem mul_neg' (A : TKer N S S') (C : TKer N S' S'') : A.mul (-C) = -A.mul C := by
  funext n s s''
  unfold TKer.mul
  simp only [Pi.neg_apply, Matrix.mul_neg, tsum_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-! ## Finite rows and columns of products -/

theorem finite_mul_row {F : TKer N S S'} {G : TKer N S' S''}
    (hF : ∀ s, {s' | ∃ a, F a s s' ≠ 0}.Finite) (hG : ∀ s', {s'' | ∃ b, G b s' s'' ≠ 0}.Finite) (s : S) :
    {s'' | ∃ n, F.mul G n s s'' ≠ 0}.Finite :=
  ((hF s).biUnion fun s' _ => hG s').subset fun _ ⟨_, hn⟩ => by
    obtain ⟨s', h1, h2⟩ := YMFlow.Lib.Resolvent.mul_ne_zero_imp hn
    exact Set.mem_biUnion h1 h2

theorem finite_sub_col {F G : TKer N S S'} (hF : ∀ s', {s | ∃ a, F a s s' ≠ 0}.Finite)
    (hG : ∀ s', {s | ∃ a, G a s s' ≠ 0}.Finite) (s' : S') : {s | ∃ a, (F - G) a s s' ≠ 0}.Finite :=
  ((hF s').union (hG s')).subset fun s ⟨a, ha⟩ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_not] at h
    exact ha (by rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h.1 a, h.2 a, sub_zero])

/-! ## Products with a kernel of finite columns -/

theorem mm_finR {A : S × LieIdx N → S' × LieIdx N → T3} {H : TKer N S' S''}
    (hH : ∀ s'', {s' | ∃ c, H c s' s'' ≠ 0}.Finite) (p : S × LieIdx N) (q : S'' × LieIdx N) :
    mm A (tl H.lab) p q =
      ∑ r ∈ ((hH q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset, A p r * tl H.lab r q :=
  tsum_eq_sum fun r hr => by rw [YMFlow.Lib.Resolvent.lab_zero_of_finR hH q r hr, mul_zero]

theorem n3_mm_finR_le {A : S × LieIdx N → S' × LieIdx N → T3} {H : TKer N S' S''}
    (hH : ∀ s'', {s' | ∃ c, H c s' s'' ≠ 0}.Finite) (p : S × LieIdx N) (q : S'' × LieIdx N) :
    n3 (mm A (tl H.lab) p q) ≤
      ∑ r ∈ ((hH q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset, n3 (A p r) * n3 (tl H.lab r q) := by
  rw [mm_finR hH]
  exact (n3_sum_le _ _).trans (Finset.sum_le_sum fun r _ => n3_mul_le _ _)

/-- A kernel with decaying columns times a kernel with finite columns has decaying columns. -/
theorem cd_mul_fin {dS : SiteData S} (hw : ∀ p, 0 ≤ wS (N := N) dS p) {F : TKer N S S'} {G : TKer N S' S''}
    (hF : YMFlow.Lib.Resolvent.CD dS F) (hG : ∀ s'', {s' | ∃ b, G b s' s'' ≠ 0}.Finite) : YMFlow.Lib.Resolvent.CD dS (F.mul G) := fun q K => by
  rw [NN.mul_lab (YMFlow.Lib.Resolvent.nn_finR hG)]
  choose C hC0 hC using fun r => hF r K
  refine ⟨∑ r ∈ ((hG q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset, C r * n3 (tl G.lab r q),
    Finset.sum_nonneg fun r _ => mul_nonneg (hC0 r) (n3_nonneg _), fun p => ?_⟩
  calc n3 (mm (tl F.lab) (tl G.lab) p q) * wS dS p ^ K
      ≤ (∑ r ∈ ((hG q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset,
          n3 (tl F.lab p r) * n3 (tl G.lab r q)) * wS dS p ^ K :=
        mul_le_mul_of_nonneg_right (n3_mm_finR_le hG p q) (pow_nonneg (hw p) K)
    _ = ∑ r ∈ ((hG q.1).prod (Set.finite_univ (α := LieIdx N))).toFinset,
          (n3 (tl F.lab p r) * wS dS p ^ K) * n3 (tl G.lab r q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring1
    _ ≤ _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hC r p) (n3_nonneg _)

theorem sm_mul_right {ι : Type} {u : ι → T3} (h : Summable fun i => n3 (u i)) (a : T3) :
    Sm fun i => u i * a :=
  Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (fun _ => n3_mul_le _ _) (h.mul_right (n3 a))

/-- A triple whose last vector has finite support. -/
theorem trip_fin {β γ : Type} {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (T : Finset γ)
    (hu' : ∀ c ∉ T, u' c = 0) (h1 : ∀ c, Summable fun b => n3 (u b) * n3 (B b c)) : Trip u B u' := by
  have h1' : ∀ c, Sm fun b => u b * B b c := fun c =>
    Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (fun b => n3_mul_le _ _) (h1 c)
  refine ⟨h1', fun b => summable_of_ne_finset_zero (s := T) fun c hc => by
    show n3 (B b c * u' c) = 0
    rw [hu' c hc, mul_zero, n3_zero], ?_⟩
  have hinj : Function.Injective fun p : T × β => (p.2, (p.1 : γ)) := fun p p' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.2) h.1
  refine (hinj.summable_iff fun x hx => ?_).1 ?_
  · have : x.2 ∉ T := fun h => hx ⟨(⟨x.2, h⟩, x.1), rfl⟩
    show n3 (u x.1 * B x.1 x.2 * u' x.2) = 0
    rw [hu' _ this, mul_zero, n3_zero]
  · exact sm_fin_prod fun i => sm_mul_right (h1' i) (u' (i : γ))

/-- **`(FG)H = F(GH)`** when `FG` converges absolutely and `H` has finite columns. -/
theorem assoc_finR {F : TKer N S S'} {G : TKer N S' S''} {H : TKer N S'' S'''} (h1 : NN F G)
    (hH : ∀ s''', {s'' | ∃ c, H c s'' s''' ≠ 0}.Finite) : (F.mul G).mul H = F.mul (G.mul H) := by
  refine YMFlow.Lib.Resolvent.assoc_of h1 (YMFlow.Lib.Resolvent.nn_finR hH) (YMFlow.Lib.Resolvent.nn_finR hH) (fun p q => ?_) fun p q =>
    trip_fin _ (fun r hr => YMFlow.Lib.Resolvent.lab_zero_of_finR hH q r hr) fun c => h1 p c
  rw [NN.mul_lab (YMFlow.Lib.Resolvent.nn_finR hH)]
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (n3_nonneg _) (n3_nonneg _))
    (fun r => mul_le_mul_of_nonneg_left (n3_mm_finR_le hH r q) (n3_nonneg _)) ?_
  simp only [Finset.mul_sum]
  refine summable_sum fun r' _ => ?_
  simpa only [mul_assoc] using (h1 p r').mul_right (n3 (tl H.lab r' q))

end YMFlow.M3.Proofs.Joint
