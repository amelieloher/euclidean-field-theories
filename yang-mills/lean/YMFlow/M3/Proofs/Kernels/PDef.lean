module

public import YMFlow.M3.Proofs.Kernels.PadSym
public import YMFlow.M3.Proofs.Kernels.QInv

/-!
# l.kernels, helper: the kernels `p = 𝒫 ⊕ 𝒟*𝒟` and `v = 𝒟` on links and points

`pU n` has the block `[tⁿ]Υ(m',m)𝒫(t)(e,e')` (links) and, for `n = 0`, the lattice Laplacian (points); `vU 0` has the
block `s(e,x)` (a link and a point). In transport frames the coefficients of `𝒟*𝒟` and `𝒟` of positive order vanish.
Here: translation invariance, moments, and the moments of `vU`.
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The kernel of `𝒟*𝒟` at `t = 0`: `Σ_{e ∋ x} s(e,x)s(e,y)`. -/
def lapS (x y : Pt ℤ) : ℝ := ∑ i : Dir, (Lib.Taylor.sg (x - unit i, i) y - Lib.Taylor.sg (x, i) y)

/-- The frame coefficients of `𝒫 ⊕ 𝒟*𝒟`. -/
def pU (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (u u' : Us) : LieEnd N :=
  if n ≤ 2 then
    match u.2, u'.2 with
    | some i, some j => Lib.Taylor.tcM n fun t => Lib.Taylor.Phi W X t (u.1, i) (u'.1, j)
    | none, none => if n = 0 then lapS u.1 u'.1 • 1 else 0
    | _, _ => 0
  else 0

/-- The frame coefficients of `𝒟`. -/
def vU (N : ℕ) (n : ℕ) (u u' : Us) : LieEnd N :=
  match u.2, u'.2 with
  | some i, none => if n = 0 then Lib.Taylor.sg (u.1, i) u'.1 • 1 else 0
  | _, _ => 0

section P

variable (W : LocalTerms N c Cj) (X : Lie N)

lemma pU_LL {n : ℕ} (hn : n ≤ 2) (x x' : Pt ℤ) (i j : Dir) :
    pU W X n (x, some i) (x', some j) = Lib.Taylor.tcM n fun t => Lib.Taylor.Phi W X t (x, i) (x', j) := if_pos hn

lemma pU_PP (n : ℕ) (x x' : Pt ℤ) :
    pU W X n (x, none) (x', none) = if n = 0 then lapS x x' • 1 else 0 := by
  unfold pU
  split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma pU_LP (n : ℕ) (x x' : Pt ℤ) (i : Dir) : pU W X n (x, some i) (x', none) = 0 := by
  unfold pU; split_ifs <;> rfl

lemma pU_PL (n : ℕ) (x x' : Pt ℤ) (i : Dir) : pU W X n (x, none) (x', some i) = 0 := by
  unfold pU; split_ifs <;> rfl

lemma pU_hi {n : ℕ} (hn : ¬n ≤ 2) : pU W X n = 0 := by
  funext u u'; unfold pU; rw [if_neg hn]; rfl

end P

lemma sg_tr (x y : Pt ℤ) (i : Dir) : Lib.Taylor.sg (x, i) y = Lib.Taylor.sg (0, i) (y - x) := by
  have := Lib.Taylor.sg_shL x (0, i) (y - x)
  rwa [Lib.Misc.tl, zero_add, sub_add_cancel] at this

lemma lapS_tr (x y : Pt ℤ) : lapS x y = lapS 0 (y - x) := by
  unfold lapS
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sg_tr (x - unit i), sg_tr x, sg_tr (0 - unit i)]
  congr 2
  abel

lemma tik_pU (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : ℕ) : TIK padL padL (pU W X n) := by
  rintro ⟨x, o⟩ ⟨x', o'⟩
  by_cases hn : n ≤ 2
  swap
  · rw [pU_hi W X hn]; rfl
  show pU W X n (x, o) (x', o') = pU W X n (0, o) (x' - x, o')
  cases o with
  | none =>
    cases o' with
    | none => rw [pU_PP, pU_PP, lapS_tr x x', lapS_tr 0 (x' - x), sub_zero]
    | some j => rw [pU_PL, pU_PL]
  | some i =>
    cases o' with
    | none => rw [pU_LP, pU_LP]
    | some j =>
      rw [pU_LL W X hn, pU_LL W X hn]
      congr 1
      funext t
      have := Lib.Taylor.Phi_shift W hX t x (0, i) (x' - x, j)
      rwa [Lib.Misc.tl, Lib.Misc.tl, zero_add, sub_add_cancel] at this

lemma tik_vU (n : ℕ) : TIK padL padL (vU N n) := by
  rintro ⟨x, o⟩ ⟨x', o'⟩
  show vU N n (x, o) (x', o') = vU N n (0, o) (x' - x, o')
  cases o with
  | none => cases o' <;> rfl
  | some i =>
    cases o' with
    | some j => rfl
    | none => simp only [vU]; rw [sg_tr x x']

lemma mom_of_support {p : Pt ℤ → ℂ} (S : Finset (Pt ℤ)) (h : ∀ z ∉ S, p z = 0) (u : Pt ℤ → Dir → ℝ) : Mom p u :=
  fun M => summable_of_ne_finset_zero (s := S) fun z hz => by rw [h z hz, norm_zero, zero_mul]

/-- The displacements of a pair of links are those of the Fourier series of `q̂`. -/
lemma uU_link (i j : Dir) (y : Pt ℤ) : uU (some i) (some j) y = Lib.Misc.dv (Lib.Laplace.eO i) (-y, j) := by
  funext a
  show (y a : ℝ) + ((1 / 2 : ℝ) • Pi.single i 1 : Dir → ℝ) a - ((1 / 2 : ℝ) • Pi.single j 1 : Dir → ℝ) a =
    midpt (Lib.Laplace.eO i) a - midpt (-y, j) a
  show _ = (((0 : Pt ℤ) a : ℤ) : ℝ) + ((1 / 2 : ℝ) • Pi.single i 1 : Dir → ℝ) a -
    ((((-y : Pt ℤ) a : ℤ) : ℝ) + ((1 / 2 : ℝ) • Pi.single j 1 : Dir → ℝ) a)
  simp only [Pi.zero_apply, Pi.neg_apply, Int.cast_zero, Int.cast_neg]
  ring

lemma cKer_link (W : LocalTerms N c Cj) (X : Lie N) {n : ℕ} (hn : n ≤ 2) (i j : Dir) (γ δ : LieIdx N) (y : Pt ℤ) :
    cKer padL padL (pU W X n) (some i) (some j) γ δ y = Lib.Laplace.cc W X j n (Lib.Laplace.eO i) γ δ (-y, j) := by
  show ((pU W X n (0, some i) (-y, some j) γ δ : ℝ) : ℂ) = _
  rw [pU_LL W X hn, Lib.Laplace.cc, Lib.OneStep.wv, if_pos rfl, one_mul]
  rfl

lemma cKer_pt (W : LocalTerms N c Cj) (X : Lie N) (n : ℕ) (γ δ : LieIdx N) (y : Pt ℤ) :
    cKer padL padL (pU W X n) none none γ δ y = if n = 0 then (lapS 0 (-y) : ℂ) * (1 : Matrix (LieIdx N) (LieIdx N) ℂ) γ δ
      else 0 := by
  show ((pU W X n (0, none) (-y, none) γ δ : ℝ) : ℂ) = _
  rw [pU_PP]
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  · simp

/-- The support of `lapS 0 ∘ neg`. -/
def lapN : Finset (Pt ℤ) := Finset.univ.biUnion fun i : Dir => {0, unit i, -unit i}

lemma lapS_support {y : Pt ℤ} (hy : y ∉ lapN) : lapS 0 (-y) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : y ≠ 0 ∧ y ≠ unit i ∧ y ≠ -unit i := by
    refine ⟨fun h => hy ?_, fun h => hy ?_, fun h => hy ?_⟩ <;>
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [h]⟩
  have h1 : -y ≠ 0 := fun h' => h.1 (neg_eq_zero.1 h')
  have h2 : -y ≠ -unit i := fun h' => h.2.1 (neg_injective h')
  have h3 : -y ≠ unit i := fun h' => h.2.2 (by rw [← h', neg_neg])
  simp [Lib.Taylor.sg, Link.tgt, h1, h2, h3]

lemma inj_neg_link (j : Dir) : Function.Injective fun y : Pt ℤ => ((-y, j) : Link ℤ) := fun _ _ h =>
  neg_injective (Prod.mk.inj h).1

lemma momK_pU (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (n : ℕ) : MomK padL padL (pU W X n) := by
  intro o o' γ δ
  by_cases hn : n ≤ 2
  swap
  · rw [pU_hi W X hn]; exact mom_of_support ∅ (fun _ _ => by simp [cKer]) _
  cases o with
  | none =>
    cases o' with
    | none => exact mom_of_support lapN (fun y hy => by rw [cKer_pt, lapS_support hy]; simp) _
    | some j => exact mom_of_support ∅ (fun y _ => by
        show ((pU W X n (0, none) (-y, some j) γ δ : ℝ) : ℂ) = 0
        rw [pU_PL]; simp) _
  | some i =>
    cases o' with
    | none => exact mom_of_support ∅ (fun y _ => by
        show ((pU W X n (0, some i) (-y, none) γ δ : ℝ) : ℂ) = 0
        rw [pU_LP]; simp) _
    | some j =>
      intro M
      have h0 := hc_qh W hX hn (i, γ) (j, δ) 0
      have hM := hc_qh W hX hn (i, γ) (j, δ) M
      have h := ((h0.add hM).mul_left (2 ^ M : ℝ)).comp_injective (inj_neg_link j)
      refine Summable.of_nonneg_of_le (fun y => by positivity) (fun y => ?_) h
      rw [cKer_link W X hn, show uY padL padL (some i) (some j) y = _ from uU_link i j y]
      show _ ≤ (2 : ℝ) ^ M * (‖Lib.Laplace.cc W X j n (Lib.Laplace.eO i) γ δ (-y, j)‖ * ‖Lib.Misc.dv (Lib.Laplace.eO i) (-y, j)‖ ^ 0 +
        ‖Lib.Laplace.cc W X j n (Lib.Laplace.eO i) γ δ (-y, j)‖ * ‖Lib.Misc.dv (Lib.Laplace.eO i) (-y, j)‖ ^ M)
      have hx := norm_nonneg (Lib.Misc.dv (Lib.Laplace.eO i) (-y, j))
      rw [← mul_add, pow_zero, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc (1 + ‖Lib.Misc.dv (Lib.Laplace.eO i) (-y, j)‖) ^ M ≤ 2 ^ (M - 1) * (1 ^ M + ‖Lib.Misc.dv (Lib.Laplace.eO i) (-y, j)‖ ^ M) :=
            add_pow_le zero_le_one hx M
        _ ≤ 2 ^ M * (1 + ‖Lib.Misc.dv (Lib.Laplace.eO i) (-y, j)‖ ^ M) := by
            rw [one_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)

/-! ## The data of `v` -/

lemma cKer_v (i : Dir) (γ δ : LieIdx N) (y : Pt ℤ) : cKer padL padL (vU N 0) (some i) none γ δ y =
    (Lib.Taylor.sg (0, i) (-y) : ℂ) * (1 : Matrix (LieIdx N) (LieIdx N) ℂ) γ δ := by
  show ((vU N 0 (0, some i) (-y, none) γ δ : ℝ) : ℂ) = _
  simp only [vU, if_true]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

lemma sg_support {i : Dir} {y : Pt ℤ} (hy : y ∉ ({0, -unit i} : Finset (Pt ℤ))) : Lib.Taylor.sg (0, i) (-y) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have h1 : -y ≠ 0 := fun h' => hy.1 (neg_eq_zero.1 h')
  have h2 : -y ≠ unit i := fun h' => hy.2 (by rw [← h', neg_neg])
  simp [Lib.Taylor.sg, Link.tgt, h1, h2]

lemma tsum_sg0 (i : Dir) (G : Pt ℤ → ℂ) : ∑' y, (Lib.Taylor.sg (0, i) (-y) : ℂ) * G y = G (-unit i) - G 0 := by
  have hne : (0 : Pt ℤ) ≠ -unit i := fun h => Lib.Misc.unit_ne_zero i (neg_eq_zero.1 h.symm)
  rw [tsum_eq_sum (s := {0, -unit i}) (fun y hy => by rw [sg_support hy]; simp), Finset.sum_pair hne]
  have h1 : Lib.Taylor.sg (0, i) (-(0 : Pt ℤ)) = -1 := by
    simp [Lib.Taylor.sg, Link.tgt, (Lib.Misc.unit_ne_zero i).symm]
  have h2 : Lib.Taylor.sg (0, i) (-(-unit i : Pt ℤ)) = 1 := by
    simp [Lib.Taylor.sg, Link.tgt, Lib.Misc.unit_ne_zero i]
  rw [h1, h2]
  push_cast; ring

lemma cKer_v_off {n : ℕ} {o o' : Option Dir} (h : ¬(n = 0 ∧ o ≠ none ∧ o' = none)) (γ δ : LieIdx N) (y : Pt ℤ) :
    cKer padL padL (vU N n) o o' γ δ y = 0 := by
  show ((vU N n (0, o) (-y, o') γ δ : ℝ) : ℂ) = 0
  have : vU N n (0, o) (-y, o') = 0 := by
    cases o with
    | none => cases o' <;> rfl
    | some i =>
      cases o' with
      | some j => rfl
      | none =>
        have : n ≠ 0 := fun hn => h ⟨hn, by simp, rfl⟩
        simp only [vU, if_neg this]
  rw [this]; simp

lemma momK_vU (n : ℕ) : MomK padL padL (vU N n) := by
  intro o o' γ δ
  by_cases h : n = 0 ∧ o ≠ none ∧ o' = none
  · obtain ⟨rfl, ho, rfl⟩ := h
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    exact mom_of_support {0, -unit i} (fun y hy => by rw [cKer_v, sg_support hy]; simp) _
  · exact mom_of_support ∅ (fun y _ => cKer_v_off h γ δ y) _

lemma uU_v (i : Dir) (y : Pt ℤ) (a : Dir) : uU (some i) none y a = y a + if a = i then 1 / 2 else 0 := by
  show (y a : ℝ) + ((1 / 2 : ℝ) • Pi.single i 1 : Dir → ℝ) a - (0 : Dir → ℝ) a = _
  by_cases h : a = i
  · subst h; simp
  · simp [h]

lemma unit_cast (i a : Dir) : ((unit i : Pt ℤ) a : ℂ) = if a = i then 1 else 0 := by
  by_cases h : a = i
  · subst h; simp [unit]
  · simp [unit, h]

end YMFlow.M3.Proofs.Kernels
