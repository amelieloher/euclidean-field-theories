module

public import YMFlow.M3.Proofs.Joint.Lap
public import YMFlow.Lib.Taylor.Taylor20

/-!
# x.joint, helper: the fields on the tree orthogonal to the internal gradients

A kernel whose columns are fine fields on the tree `𝒯` and which is annihilated by `𝒟∘*` is zero (`tree_ker`): at `t = 0`
the value at a link `e₀ ∈ 𝒯` is the pairing with the gradient of an internal function of finite support whose differences
on `𝒯` are `δ_{e₀}`; then order by order in `t`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ}

theorem lamA_coarse {b : ℕ} (A : Field ℤ ℝ) {x : Pt ℤ} (hx : InCoarseZ b x) : lamA b A x = 0 := by
  have h : YMFlow.Lib.Misc.modP b x = 0 := funext fun i => Int.emod_eq_zero_of_dvd (hx i)
  simp [lamA, pathSum, h]

theorem finite_at (x : Pt ℤ) : {e : Link ℤ | x = e.tgt ∨ x = e.1}.Finite := by
  refine (Set.finite_range fun p : Dir × Bool => ((if p.2 then x else x - unit p.1, p.1) : Link ℤ)).subset ?_
  rintro e (h | h)
  · exact ⟨(e.2, false), Prod.ext (by simp [h, Link.tgt]) rfl⟩
  · exact ⟨(e.2, true), Prod.ext (by simp [h]) rfl⟩

/-- A scalar field on the tree whose divergence vanishes off `bℤ⁴` is zero. -/
theorem tree_zero {b : ℕ} (hb : 1 ≤ b) {u : Link ℤ → ℝ} (hu : ∀ e, ¬ inTree b e → u e = 0)
    (hd : ∀ x, ¬ InCoarseZ b x → ∑' e : Link ℤ, ((if x = e.tgt then 1 else 0) - if x = e.1 then 1 else 0) * u e = 0)
    (e₀ : Link ℤ) : u e₀ = 0 := by
  by_cases h0 : inTree b e₀
  swap
  · exact hu e₀ h0
  set A : Link ℤ →₀ ℝ := Finsupp.single e₀ 1
  set φ := lamF hb A
  have hs : ∀ x, Summable fun e : Link ℤ => φ x * (((if x = e.tgt then 1 else 0) - if x = e.1 then 1 else 0) * u e) :=
    fun x => summable_of_hasFiniteSupport ((finite_at x).subset fun e he => by
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      exact he (by simp [h1, h2]))
  have h1 : ∑ x ∈ φ.support, ∑' e : Link ℤ,
      φ x * (((if x = e.tgt then 1 else 0) - if x = e.1 then 1 else 0) * u e) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [tsum_mul_left]
      by_cases hx : InCoarseZ b x
      · rw [show φ x = 0 from lamA_coarse _ hx, zero_mul]
      · rw [hd x hx, mul_zero]
  rw [← Summable.tsum_finsetSum fun x _ => hs x] at h1
  have h2 : ∀ e : Link ℤ, ∑ x ∈ φ.support,
      φ x * (((if x = e.tgt then 1 else 0) - if x = e.1 then 1 else 0) * u e) = if e = e₀ then u e₀ else 0 := by
    intro e
    have e1 : ∀ y, ∑ x ∈ φ.support, φ x * (if x = y then 1 else 0) = φ y := fun y => by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
      split_ifs with h <;> simp [h]
    have e2 : ∑ x ∈ φ.support, φ x * (((if x = e.tgt then 1 else 0) - if x = e.1 then 1 else 0) * u e) =
        (φ e.tgt - φ e.1) * u e := by
      rw [← e1 e.tgt, ← e1 e.1, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2]
    by_cases he : inTree b e
    · have h3 : φ e.tgt - φ e.1 = A e := grad_lamA_tree hb A he
      rw [h3, Finsupp.single_apply]
      by_cases h : e = e₀
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
    · have hne : e ≠ e₀ := fun h => he (by rw [h]; exact h0)
      rw [hu e he, mul_zero, if_neg hne]
  rw [tsum_congr h2, tsum_ite_eq] at h1
  exact h1

/-- **The tree lemma.** -/
theorem tree_ker {b : ℕ} (hb : 1 ≤ b) {X : Lie N} {S : Type} {R : TKer N (Link ℤ) S}
    (hR : ∀ n e s, ¬ inTree b e → R n e s = 0) (hD : (fineD b X).adj.mul R = 0) : R = 0 := by
  have key : ∀ n : ℕ, ∀ hn : n < 3, (∀ m : Fin 3, (m : ℕ) < n → ∀ e s, R m e s = 0) → ∀ e s, R ⟨n, hn⟩ e s = 0 := by
    intro n hn hm e s
    ext α β
    refine tree_zero hb (u := fun e => R ⟨n, hn⟩ e s α β) (fun e he => by rw [hR _ _ _ he]; rfl) (fun x hx => ?_) e
    have h1 : (∑' e, (fineD b X 0 e x).transpose * R ⟨n, hn⟩ e s) = 0 := by
      have h := congrFun (congrFun (congrFun hD ⟨n, hn⟩) x) s
      unfold TKer.mul at h
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single ⟨n, hn⟩] at h
      · simpa [TKer.adj] using h
      · intro m _ hmn
        rw [if_neg]
        intro h'
        exact hmn (Fin.ext (by simpa using h'))
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with h'
        · have hlt : (m : ℕ) < n := by
            have : (a : ℕ) ≠ 0 := fun h0 => ha (Fin.ext h0)
            simp only at h'
            omega
          simp [hm m hlt]
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    have hfin : Summable fun e => (fineD b X 0 e x).transpose * R ⟨n, hn⟩ e s :=
      summable_of_hasFiniteSupport ((finite_at x).subset fun e he => by
        by_contra h
        obtain ⟨h1, h2⟩ := not_or.1 h
        refine he ?_
        have : fineD b X 0 e x = 0 := by
          ext γ δ
          rw [fineD0_entry]
          simp [h1, h2]
        simp [this])
    have h2 := congrFun (congrFun h1 α) β
    rw [YMFlow.Lib.Misc.mat_tsum_apply_real hfin] at h2
    refine (tsum_congr fun e => ?_).trans h2
    rw [Matrix.mul_apply, Finset.sum_eq_single α]
    · rw [Matrix.transpose_apply, fineD0_entry, if_neg hx]
      simp
    · intro γ _ hγ
      rw [Matrix.transpose_apply, fineD0_entry, if_neg hx]
      simp [Ne.symm hγ]
    · exact fun h => absurd (Finset.mem_univ _) h
  funext n e s
  have h0 := key 0 (by norm_num) (fun m hm => absurd hm (Nat.not_lt_zero _))
  have h1 := key 1 (by norm_num) fun m hm => by
    have : m = 0 := Fin.ext (by simpa using Nat.lt_one_iff.1 hm)
    subst this; exact h0
  have h2 := key 2 (by norm_num) fun m hm => by
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  fin_cases n
  · exact h0 e s
  · exact h1 e s
  · exact h2 e s

end YMFlow.M3.Proofs.Joint
