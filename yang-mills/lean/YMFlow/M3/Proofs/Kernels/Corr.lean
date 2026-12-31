module

public import YMFlow.M3.Proofs.Kernels.SgPerm

/-!
# l.kernels, helper: the corrected functions

`Kf = (2π)⁻⁴ext(ĝ_n) - h_n` with the polynomials `h_n` of the asymptotics; on the cosets `Kf = LG + F`. Linear relations
between the entries of `ĝ_n` (with signed permutations of the coordinates) which hold for the singular parts `LG` pass
to `Kf`.
-/

@[expose] public section

noncomputable section

open Set Complex MeasureTheory

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ} {χ : ℝ → ℝ}

/-- Functions of the order, the two types and the two colours. -/
abbrev EntF (N : ℕ) : Type := ℕ → Option Dir → Option Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ

/-- The decomposition of `(2π)⁻⁴ext(ĝ)`. -/
structure Corr (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (F h : EntF N) : Prop where
  cl : ∀ n : ℕ, n ≤ 2 → ∀ o o' δ β, IsCl (2 * n - 4) 1 (F n o o' δ β)
  adm : ∀ n ≤ 2, ∀ o o' δ β, Adm n (h n o o' δ β)
  eq : ∀ n ≤ 2, ∀ o o' δ β, ∀ d ∈ cosU o o', cpi * ext χ 3 (entF (ghat X p) n o o' δ β) d =
    LG X n (o, δ) (o', β) d + F n o o' δ β d + h n o o' δ β d

lemma exists_corr (hE : M3.Extension.Stmt) (hχ : IsCutoff χ) {X : Lie N} {p : ℕ → Us → Us → LieEnd N}
    (hp : NearP X p) : ∃ F h : EntF N, Corr χ X p F h := by
  have H : ∀ (n : ℕ) o o' δ β, ∃ F h, n ≤ 2 → IsCl (2 * n - 4) 1 F ∧ Adm n h ∧ ∀ d ∈ cosU o o',
      cpi * ext χ 3 (entF (ghat X p) n o o' δ β) d = LG X n (o, δ) (o', β) d + F d + h d := fun n o o' δ β => by
    by_cases hn : n ≤ 2
    · obtain ⟨F, h, H⟩ := asym hE hχ hp hn o o' δ β
      exact ⟨F, h, fun _ => H⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose F h H using H
  exact ⟨F, h, fun n hn o o' δ β => (H n o o' δ β hn).1, fun n hn o o' δ β => (H n o o' δ β hn).2.1,
    fun n hn o o' δ β => (H n o o' δ β hn).2.2⟩

/-- The corrected functions. -/
def Kf (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N) (h : EntF N) : EntF N := fun n o o' δ β d =>
  cpi * ext χ 3 (entF (ghat X p) n o o' δ β) d - h n o o' δ β d

variable {X : Lie N} {p : ℕ → Us → Us → LieEnd N} {F h : EntF N}

lemma Corr.Kf_eq (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (δ β : LieIdx N) {d : Dir → ℝ}
    (hd : d ∈ cosU o o') : Kf χ X p h n o o' δ β d = LG X n (o, δ) (o', β) d + F n o o' δ β d := by
  rw [Kf, C.eq n hn o o' δ β d hd, add_sub_cancel_right]

lemma SymBd.comp_lin {a : ℤ} {σ : (Dir → ℝ) → ℂ} (h : SymBd a σ) (T : SgPerm) : SymBd a fun k => σ (T.lin k) := by
  refine ⟨h.1.comp T.lin.continuous.continuousOn fun k hk => ?_, ?_⟩
  · exact ⟨fun h0 => hk.1 (by simpa using h0), by simpa using hk.2⟩
  · obtain ⟨C, hC⟩ := h.2
    refine ⟨C, fun k hk hk1 => ?_⟩
    have := hC (T.lin k) (by simpa using hk) (by simpa using hk1)
    simpa using this

lemma entF_symBd (hp : NearP X p) {n : ℕ} (hn : n ≤ 2) (o o' : Option Dir) (δ β : LieIdx N) :
    SymBd (-6) (entF (ghat X p) n o o' δ β) := by
  have h : IsSy ((-6 : ℤ) : ℝ) (ghat X p n) := by
    refine (isSy_gF hp.sd hn).mono ?_
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    push_cast; linarith
  exact (h.entry (o, δ) (o', β)).symBd

/-- **Symmetries of the corrected functions.** -/
theorem Corr.sym (hχ : IsCutoff χ) (hp : NearP X p) (C : Corr χ X p F h) {n : ℕ} (hn : n ≤ 2) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (P P' : ι → Ui N) (T : ι → SgPerm) {L : Set (Dir → ℝ)} (hL : LatInv L)
    (hT : ∀ i, ∀ d ∈ L, (T i).lin d ∈ cosU (P i).1 (P' i).1)
    (h1 : ∀ k ∈ Om, ∑ i, c i * ghat X p n ((T i).lin k) (P i) (P' i) = 0)
    (h2 : ∀ d ∈ L, ∑ i, c i * LG X n (P i) (P' i) ((T i).lin d) = 0) :
    ∀ d ∈ L, ∑ i, c i * Kf χ X p h n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) = 0 := by
  have e1 : ∀ d, ∑ i, c i * (cpi * ext χ 3 (entF (ghat X p) n (P i).1 (P' i).1 (P i).2 (P' i).2) ((T i).lin d)) = 0 :=
    fun d => by
      have hb : ∀ i, SymBd (-6) fun k => c i * entF (ghat X p) n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin k) :=
        fun i => ((entF_symBd hp hn _ _ _ _).comp_lin (T i)).const_mul _
      have h3 := ext_sum hχ Finset.univ (fun i _ => hb i) (n := 3) (by norm_num) d
      have h4 : ext χ 3 (fun k => ∑ i, c i * entF (ghat X p) n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin k)) d =
          ext χ 3 (fun _ => 0) d := ext_congr χ 3 (fun k hk => h1 k hk) d
      rw [h4] at h3
      have h0 : ext χ 3 (fun _ => (0 : ℂ)) d = 0 := by simp [ext]
      rw [h0] at h3
      simp only [SgPerm.ext_lin]
      calc _ = cpi * ∑ i, ext χ 3 (fun k => c i * entF (ghat X p) n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin k)) d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ext_const_mul]; ring
        _ = 0 := by rw [← h3, mul_zero]
  have hA : Adm n fun d => ∑ i, c i * h n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) := by
    refine ⟨isPoly_sum _ fun i _ => ((C.adm n hn _ _ _ _).1.comp_lin (T i)).const_mul _, fun h2 => ?_⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zero, (C.adm n hn _ _ _ _).2 h2, mul_zero]
  have hD : IsCl (2 * n - 4) 1 fun d => -∑ i, c i * F n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) :=
    (IsCl.sum _ fun i _ => ((C.cl n hn _ _ _ _).comp_lin (T i)).const_mulC (c i)).neg
  have h0 : Adm n fun _ => 0 := ⟨isPoly_zero, fun _ => rfl⟩
  have key : ∀ d ∈ L, ∑ i, c i * h n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) =
      -∑ i, c i * F n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) := fun d hd => by
    have h3 := e1 d
    have h4 := h2 d hd
    rw [Finset.sum_congr rfl fun i _ => by
      rw [C.eq n hn (P i).1 (P' i).1 (P i).2 (P' i).2 _ (hT i d hd), mul_add, mul_add]] at h3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
    rw [show ∑ i, c i * LG X n ((P i).1, (P i).2) ((P' i).1, (P' i).2) ((T i).lin d) = 0 from h4, zero_add] at h3
    linear_combination h3
  have hz := Adm.unique hn hA h0 hL hD fun d hd _ => by rw [key d hd, sub_zero]
  intro d hd
  have h3 := e1 d
  have h4 := hz d
  beta_reduce at h4
  calc _ = ∑ i, c i * (cpi * ext χ 3 (entF (ghat X p) n (P i).1 (P' i).1 (P i).2 (P' i).2) ((T i).lin d)) -
        ∑ i, c i * h n (P i).1 (P' i).1 (P i).2 (P' i).2 ((T i).lin d) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Kf]; ring
    _ = 0 := by rw [h3, h4, sub_zero]

end YMFlow.M3.Proofs.Kernels
