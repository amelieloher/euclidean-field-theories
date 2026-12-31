module

public import YMFlow.M3.Proofs.Kernels.SymD

/-!
# l.kernels, helper: the classes of functions at infinity

`IsCl s m f`: `f` smooth on `Uo = {‖x‖ > 1/8}` with `‖D^q f(x)‖ ≤ C_q‖x‖^{s-q}L(x)^m` for `‖x‖ ≥ 1/4`, where
`L(x) = log(2 + ‖x‖)` (derivatives within `Uo`, which is open). Closed under sums, bilinear maps (Leibniz; the
exponents and the powers of `L` add), derivatives (`s ↦ s - 1`), inverses with the bound `‖f⁻¹‖ ≤ C‖x‖^{-s}`
(as `IsSy.inv`, helper SymD), and weakening. The class of `f` follows from a bound of `f` and the class of `Df`.
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The domain of the classes at infinity. -/
def Uo : Set (Dir → ℝ) := {x | 1 / 8 < ‖x‖}

lemma isOpen_Uo : IsOpen Uo := isOpen_lt continuous_const continuous_norm

lemma uniqueDiffOn_Uo : UniqueDiffOn ℝ Uo := isOpen_Uo.uniqueDiffOn

lemma mem_Uo {x : Dir → ℝ} (hx : 1 / 4 ≤ ‖x‖) : x ∈ Uo := by
  show 1 / 8 < ‖x‖; linarith

lemma pos_of_Uo {x : Dir → ℝ} (hx : x ∈ Uo) : 0 < ‖x‖ := lt_trans (by norm_num) hx

/-- `L(x) = log(2 + ‖x‖)`. -/
def Lg (x : Dir → ℝ) : ℝ := Real.log (2 + ‖x‖)

lemma log_two_le_Lg (x : Dir → ℝ) : Real.log 2 ≤ Lg x :=
  Real.log_le_log (by norm_num) (by linarith [norm_nonneg x])

lemma Lg_pos (x : Dir → ℝ) : 0 < Lg x := lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_Lg x)

/-- The weight `‖x‖^s L(x)^m`. -/
def wt (s : ℝ) (m : ℕ) (x : Dir → ℝ) : ℝ := ‖x‖ ^ s * Lg x ^ m

lemma wt_nonneg (s : ℝ) (m : ℕ) (x : Dir → ℝ) : 0 ≤ wt s m x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (pow_nonneg (Lg_pos x).le _)

lemma wt_mul {x : Dir → ℝ} (hx : 0 < ‖x‖) (s s' : ℝ) (m m' : ℕ) :
    wt s m x * wt s' m' x = wt (s + s') (m + m') x := by
  simp only [wt, Real.rpow_add hx, pow_add]; ring

lemma wt_split {x : Dir → ℝ} (hx : 0 < ‖x‖) (a b : ℝ) (m m' : ℕ) {q i : ℕ} (hi : i ≤ q) :
    wt (a - i) m x * wt (b - ((q - i : ℕ) : ℝ)) m' x = wt (a + b - q) (m + m') x := by
  rw [wt_mul hx, Nat.cast_sub hi]; congr 1; ring

/-- Weakening of the exponent: `‖x‖^s ≤ 4^{s'-s}‖x‖^{s'}` for `‖x‖ ≥ 1/4`, `s ≤ s'`. -/
lemma wt_mono_s {x : Dir → ℝ} (hx : 1 / 4 ≤ ‖x‖) {s s' : ℝ} (h : s ≤ s') (m : ℕ) :
    wt s m x ≤ (4 : ℝ) ^ (s' - s) * wt s' m x := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  unfold wt
  have e : ‖x‖ ^ s = ‖x‖ ^ s' * ‖x‖ ^ (-(s' - s)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h1 : ‖x‖ ^ (-(s' - s)) ≤ (4 : ℝ) ^ (s' - s) := by
    rw [Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [inv_le_comm₀ hx0 (by norm_num)]; linarith
  rw [e]
  have := pow_nonneg (Lg_pos x).le m
  have := Real.rpow_nonneg hx0.le s'
  calc ‖x‖ ^ s' * ‖x‖ ^ (-(s' - s)) * Lg x ^ m ≤ ‖x‖ ^ s' * (4 : ℝ) ^ (s' - s) * Lg x ^ m := by gcongr
    _ = _ := by ring

/-- Weakening of the power of `L`. -/
lemma wt_mono_m (s : ℝ) {m m' : ℕ} (h : m ≤ m') (x : Dir → ℝ) :
    wt s m x ≤ (Real.log 2)⁻¹ ^ (m' - m) * wt s m' x := by
  unfold wt
  have hL := Lg_pos x
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Lg x ^ m' = Lg x ^ m * Lg x ^ (m' - m) := by rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ (Real.log 2)⁻¹ ^ (m' - m) * Lg x ^ (m' - m) := by
    rw [← mul_pow]
    exact one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hl2]; exact log_two_le_Lg x)
  have := Real.rpow_nonneg (norm_nonneg x) s
  have := pow_nonneg hL.le m
  calc ‖x‖ ^ s * Lg x ^ m = ‖x‖ ^ s * Lg x ^ m * 1 := by ring
    _ ≤ ‖x‖ ^ s * Lg x ^ m * ((Real.log 2)⁻¹ ^ (m' - m) * Lg x ^ (m' - m)) := by gcongr
    _ = _ := by rw [e]; ring

section Space

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The bound of order `q` at infinity. -/
def ClB (s : ℝ) (m : ℕ) (f : (Dir → ℝ) → F) (q : ℕ) : Prop :=
  ∃ C : ℝ, ∀ x, 1 / 4 ≤ ‖x‖ → ‖iteratedFDerivWithin ℝ q f Uo x‖ ≤ C * wt (s - q) m x

/-- **The class at infinity** `S^{s,m}`. -/
def IsCl (s : ℝ) (m : ℕ) (f : (Dir → ℝ) → F) : Prop :=
  ContDiffOn ℝ ∞ f Uo ∧ ∀ q, ClB s m f q

lemma ClB.nonneg {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} {q : ℕ} (h : ClB s m f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 / 4 ≤ ‖x‖ → ‖iteratedFDerivWithin ℝ q f Uo x‖ ≤ C * wt (s - q) m x := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_nonneg _ _ _))⟩

lemma IsCl.bound {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (h : IsCl s m f) :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧ ∀ q x, 1 / 4 ≤ ‖x‖ → ‖iteratedFDerivWithin ℝ q f Uo x‖ ≤ C q * wt (s - q) m x := by
  choose C hC0 hC using fun q => (h.2 q).nonneg
  exact ⟨C, hC0, hC⟩

lemma iteratedFDerivWithin_Uo {f : (Dir → ℝ) → F} (q : ℕ) {x : Dir → ℝ} (hx : x ∈ Uo) :
    iteratedFDerivWithin ℝ q f Uo x = iteratedFDeriv ℝ q f x :=
  iteratedFDerivWithin_of_isOpen q isOpen_Uo hx

lemma le_infty' (q : ℕ) : ((q : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma IsCl.mono {s s' : ℝ} {m m' : ℕ} {f : (Dir → ℝ) → F} (h : IsCl s m f) (hs : s ≤ s') (hm : m ≤ m') :
    IsCl s' m' f := by
  obtain ⟨C, hC0, hC⟩ := h.bound
  refine ⟨h.1, fun q => ⟨C q * ((4 : ℝ) ^ (s' - s) * (Real.log 2)⁻¹ ^ (m' - m)), fun x hx => ?_⟩⟩
  refine (hC q x hx).trans ?_
  have h1 := wt_mono_s hx (show s - q ≤ s' - q by linarith) m
  have h2 := wt_mono_m (s' - q) hm x
  have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ (s' - q - (s - q)) := by positivity
  calc C q * wt (s - q) m x ≤ C q * ((4 : ℝ) ^ (s' - q - (s - q)) * ((Real.log 2)⁻¹ ^ (m' - m) * wt (s' - q) m' x)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) (hC0 q)
    _ = _ := by rw [show s' - q - (s - q) = s' - s by ring]; ring

lemma isCl_const (c : F) : IsCl 0 0 fun _ : Dir → ℝ => c := by
  refine ⟨contDiffOn_const, fun q => ⟨‖c‖ * 4 ^ q, fun x hx => ?_⟩⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    simp [wt]
  · rw [iteratedFDerivWithin_Uo q (mem_Uo hx), iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (wt_nonneg _ _ _)

lemma IsCl.add {s : ℝ} {m : ℕ} {f g : (Dir → ℝ) → F} (hf : IsCl s m f) (hg : IsCl s m g) :
    IsCl s m fun x => f x + g x := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  obtain ⟨D, hD0, hD⟩ := hg.bound
  refine ⟨hf.1.add hg.1, fun q => ⟨C q + D q, fun x hx => ?_⟩⟩
  have e := iteratedFDerivWithin_add_apply (hf.1.contDiffWithinAt (mem_Uo hx) |>.of_le (le_infty' q))
    (hg.1.contDiffWithinAt (mem_Uo hx) |>.of_le (le_infty' q)) uniqueDiffOn_Uo (mem_Uo hx) (i := q)
  rw [show (fun x => f x + g x) = f + g from rfl, e]
  exact (norm_add_le _ _).trans (by linarith [hC q x hx, hD q x hx])

lemma IsCl.const_smul {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) (c : ℝ) :
    IsCl s m fun x => c • f x := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨hf.1.const_smul c, fun q => ⟨‖c‖ * C q, fun x hx => ?_⟩⟩
  have e := iteratedFDerivWithin_const_smul_apply (a := c)
    (hf.1.contDiffWithinAt (mem_Uo hx) |>.of_le (le_infty' q)) uniqueDiffOn_Uo (mem_Uo hx) (i := q)
  rw [show (fun x => c • f x) = c • f from rfl, e, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC q x hx) (norm_nonneg _)

lemma IsCl.neg {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) : IsCl s m fun x => -f x := by
  simpa using hf.const_smul (-1)

lemma IsCl.sub {s : ℝ} {m : ℕ} {f g : (Dir → ℝ) → F} (hf : IsCl s m f) (hg : IsCl s m g) :
    IsCl s m fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma isCl_zero (s : ℝ) (m : ℕ) : IsCl s m fun _ : Dir → ℝ => (0 : F) := by
  refine ⟨contDiffOn_const, fun q => ⟨0, fun x hx => ?_⟩⟩
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp
  · rw [iteratedFDerivWithin_Uo q (mem_Uo hx), iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]

lemma IsCl.congr {s : ℝ} {m : ℕ} {f g : (Dir → ℝ) → F} (hf : IsCl s m f) (h : EqOn f g Uo) : IsCl s m g := by
  refine ⟨hf.1.congr fun x hx => (h hx).symm, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 q
  refine ⟨C, fun x hx => ?_⟩
  rw [← iteratedFDerivWithin_congr h (mem_Uo hx) q]
  exact hC x hx

lemma IsCl.clm {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) (L : F →L[ℝ] G) :
    IsCl s m fun x => L (f x) := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun q => ⟨‖L‖ * C q, fun x hx => ?_⟩⟩
  rw [show (fun x => L (f x)) = L ∘ f from rfl,
    L.iteratedFDerivWithin_comp_left (hf.1.contDiffWithinAt (mem_Uo hx)) uniqueDiffOn_Uo (mem_Uo hx) (le_infty' q)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC q x hx) (norm_nonneg _)

/-- The graded Leibniz bound for bilinear maps. -/
lemma clB_bilin {a b : ℝ} {m m' : ℕ} {f : (Dir → ℝ) → E} {g : (Dir → ℝ) → F} (hf : ContDiffOn ℝ ∞ f Uo)
    (hg : ContDiffOn ℝ ∞ g Uo) (B : E →L[ℝ] F →L[ℝ] G) {n : ℕ} (hfb : ∀ q ≤ n, ClB a m f q)
    (hgb : ∀ q ≤ n, ClB b m' g q) : ∀ q ≤ n, ClB (a + b) (m + m') (fun x => B (f x) (g x)) q := by
  intro q hq
  choose C hC0 hC using fun i (hi : i ≤ n) => (hfb i hi).nonneg
  choose D hD0 hD using fun i (hi : i ≤ n) => (hgb i hi).nonneg
  refine ⟨‖B‖ * ∑ i ∈ (Finset.range (q + 1)).attach, (q.choose i : ℝ) *
    C i (by have := Finset.mem_range.1 i.2; omega) * D (q - i) (by omega), fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hf hg uniqueDiffOn_Uo (mem_Uo hx) (le_infty' q)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg B)
  rw [Finset.sum_mul, ← Finset.sum_attach]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi' : (i : ℕ) ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 i.2)
  have h1 := hC i (by omega) x hx
  have h2 := hD (q - i) (by omega) x hx
  have := mul_nonneg (hC0 i (by omega)) (wt_nonneg (a - (i : ℕ)) m x)
  calc (q.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f Uo x‖ * ‖iteratedFDerivWithin ℝ (q - i) g Uo x‖
      ≤ (q.choose i : ℝ) * (C i (by omega) * wt (a - (i : ℕ)) m x) *
          (D (q - i) (by omega) * wt (b - ((q - i : ℕ) : ℝ)) m' x) := by gcongr
    _ = (q.choose i : ℝ) * C i (by omega) * D (q - i) (by omega) *
          (wt (a - (i : ℕ)) m x * wt (b - ((q - i : ℕ) : ℝ)) m' x) := by ring
    _ = _ := by rw [wt_split hx0 a b m m' hi']

lemma IsCl.bilin {a b : ℝ} {m m' : ℕ} {f : (Dir → ℝ) → E} {g : (Dir → ℝ) → F} (hf : IsCl a m f)
    (hg : IsCl b m' g) (B : E →L[ℝ] F →L[ℝ] G) : IsCl (a + b) (m + m') fun x => B (f x) (g x) :=
  ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1,
    fun q => clB_bilin hf.1 hg.1 B (n := q) (fun i _ => hf.2 i) (fun i _ => hg.2 i) q le_rfl⟩

lemma IsCl.smul {a b : ℝ} {m m' : ℕ} {f : (Dir → ℝ) → ℝ} {g : (Dir → ℝ) → F} (hf : IsCl a m f)
    (hg : IsCl b m' g) : IsCl (a + b) (m + m') fun x => f x • g x :=
  hf.bilin hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- The derivative lowers the exponent by one. -/
lemma IsCl.fderiv {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) :
    IsCl (s - 1) m fun x => fderivWithin ℝ f Uo x := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨hf.1.fderivWithin uniqueDiffOn_Uo (by simp), fun q => ⟨C (q + 1), fun x hx => ?_⟩⟩
  rw [norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Uo (mem_Uo hx)]
  refine (hC (q + 1) x hx).trans (le_of_eq ?_)
  congr 2; push_cast; ring

/-- **The class from the derivative.** -/
lemma IsCl.of_fderiv {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hc : ContDiffOn ℝ ∞ f Uo)
    (h0 : ∃ C, ∀ x, 1 / 4 ≤ ‖x‖ → ‖f x‖ ≤ C * wt s m x) (hd : IsCl (s - 1) m fun x => fderivWithin ℝ f Uo x) :
    IsCl s m f := by
  refine ⟨hc, fun q => ?_⟩
  rcases q with _ | q
  · obtain ⟨C, hC⟩ := h0
    exact ⟨C, fun x hx => by simpa using hC x hx⟩
  · obtain ⟨C, hC⟩ := hd.2 q
    refine ⟨C, fun x hx => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Uo (mem_Uo hx)]
    refine (hC x hx).trans (le_of_eq ?_)
    congr 2; push_cast; ring

end Space

section Alg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma IsCl.mul {a b : ℝ} {m m' : ℕ} {f g : (Dir → ℝ) → A} (hf : IsCl a m f) (hg : IsCl b m' g) :
    IsCl (a + b) (m + m') fun x => f x * g x :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ A)

end Alg

end YMFlow.M3.Proofs.Kernels
