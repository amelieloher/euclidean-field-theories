module

public import YMFlow.M3.Proofs.Kernels.ExtB
public import YMFlow.M3.Proofs.Kernels.ExtC
public import YMFlow.Lib.Torus.Torus09

/-!
# l.kernels, helper: the lattice calculus modulo polynomials

`EqP L F H`: `F = H + (polynomial)` on the set `L` of displacements. Polynomials grow polynomially (Lagrange
interpolation in each coordinate), so their translates can be summed against kernels with all moments. The rules:
(E2) `Σ_z p_z F(d - u_z) ≡ ext(p̂σ)` if `F ≡ ext σ`; (E3) `d_b F ≡ i ext(∂_bσ)` (face condition); (E4) the number of
subtracted Taylor terms does not matter; and `symb(p u_a) = i∂_a p̂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex Polynomial

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-! ## Growth of polynomials -/

lemma eval_bound (P : ℂ[X]) {M : ℕ} (hM : P.natDegree ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ‖P.eval (t : ℂ)‖ ≤ C * (1 + |t|) ^ M := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, by positivity, fun t => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hi' : i ≤ M := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hM
  have h1 : |t| ^ i ≤ (1 + |t|) ^ M :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi')
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

lemma natDegree_lb (m j : ℕ) (hj : j ∈ nodes m) : (lb m j).natDegree ≤ m := by
  rw [lb, Lagrange.natDegree_basis (injOn_nodeV _) hj, nodes, Finset.card_range]
  omega

lemma norm_update_le (x : Dir → ℝ) (a : Dir) (t : ℝ) : ‖Function.update x a t‖ ≤ ‖x‖ + |t| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  rcases eq_or_ne b a with rfl | hb
  · simp only [Function.update_self, Real.norm_eq_abs]; linarith [norm_nonneg x]
  · rw [Function.update_of_ne hb]; linarith [norm_le_pi_norm x b, abs_nonneg t]

lemma IsPolyD.bound_aux {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) (S : Finset Dir) :
    ∃ C, 0 ≤ C ∧ ∀ x : Dir → ℝ, (∀ a ∉ S, ∃ j ∈ nodes m, x a = j) →
      ‖h x‖ ≤ C * (1 + ‖x‖) ^ (m * S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∑ g : Dir → Fin (m + 1), ‖h (fun a => ((g a : ℕ) : ℝ))‖, by positivity, fun x hx => ?_⟩
    choose j hj hxj using fun a => hx a (Finset.notMem_empty a)
    let g : Dir → Fin (m + 1) := fun a => ⟨j a, by simpa [nodes] using hj a⟩
    have hx' : x = fun a => ((g a : ℕ) : ℝ) := funext fun a => hxj a
    simp only [Finset.card_empty, mul_zero, pow_zero, mul_one]
    rw [hx']
    exact Finset.single_le_sum (f := fun g : Dir → Fin (m + 1) => ‖h (fun a => ((g a : ℕ) : ℝ))‖)
      (fun g _ => norm_nonneg _) (Finset.mem_univ g)
  | insert a S ha ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    choose B hB0 hB using fun j : nodes m => eval_bound (lb m j) (natDegree_lb m j j.2)
    set B' := ∑ j : nodes m, B j
    have hB' : 0 ≤ B' := Finset.sum_nonneg fun j _ => hB0 j
    refine ⟨(m + 1) * (C * (1 + m) ^ (m * S.card) * B'), by positivity, fun x hx => ?_⟩
    rw [Finset.card_insert_of_notMem ha]
    have hx1 : ∀ j ∈ nodes m, ‖h (Function.update x a (j : ℝ))‖ ≤
        C * (1 + m) ^ (m * S.card) * (1 + ‖x‖) ^ (m * S.card) := by
      intro j hj
      have hup : ∀ b ∉ S, ∃ j' ∈ nodes m, Function.update x a (j : ℝ) b = j' := by
        intro b hb
        rcases eq_or_ne b a with rfl | hba
        · exact ⟨j, hj, by simp⟩
        · rw [Function.update_of_ne hba]
          exact hx b (by simp [hba, hb])
      refine (hC _ hup).trans ?_
      have hjm : (j : ℝ) ≤ m := by
        have := Finset.mem_range.1 hj; exact_mod_cast Nat.lt_succ_iff.1 this
      have h2 : 1 + ‖Function.update x a (j : ℝ)‖ ≤ (1 + m) * (1 + ‖x‖) := by
        have := norm_update_le x a j
        rw [abs_of_nonneg (by positivity)] at this
        nlinarith [norm_nonneg x, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      calc C * (1 + ‖Function.update x a (j : ℝ)‖) ^ (m * S.card)
          ≤ C * ((1 + m) * (1 + ‖x‖)) ^ (m * S.card) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have hl : ∀ j : nodes m, ‖(lb m j).eval ((x a : ℝ) : ℂ)‖ ≤ B' * (1 + ‖x‖) ^ m := fun j =>
      (hB j (x a)).trans (mul_le_mul (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j))
        (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_pi_norm x a, Real.norm_eq_abs (x a)]) m)
        (by positivity) hB')
    have e := hh.line a x (x a)
    rw [Function.update_eq_self] at e
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ nodes m, ‖h (Function.update x a (j : ℝ)) * (lb m j).eval ((x a : ℝ) : ℂ)‖
        ≤ ∑ _j ∈ nodes m, C * (1 + m) ^ (m * S.card) * (1 + ‖x‖) ^ (m * S.card) * (B' * (1 + ‖x‖) ^ m) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          exact mul_le_mul (hx1 j hj) (hl ⟨j, hj⟩) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, nodes, Finset.card_range, nsmul_eq_mul, Nat.mul_succ, pow_add]
          push_cast
          ring

/-- **Polynomials grow polynomially.** -/
lemma IsPolyD.bound {m : ℕ} {h : (Dir → ℝ) → ℂ} (hh : IsPolyD m h) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ (4 * m) := by
  obtain ⟨C, hC0, hC⟩ := hh.bound_aux Finset.univ
  refine ⟨C, hC0, fun x => ?_⟩
  have := hC x (fun a ha => absurd (Finset.mem_univ a) ha)
  simpa [Finset.card_univ, mul_comm] using this

/-! ## Polynomials -/

lemma IsPoly.add {h g : (Dir → ℝ) → ℂ} (hh : IsPoly h) (hg : IsPoly g) : IsPoly fun d => h d + g d := by
  obtain ⟨m, hm⟩ := hh
  obtain ⟨m', hm'⟩ := hg
  exact ⟨max m m', (hm.mono (le_max_left _ _)).add (hm'.mono (le_max_right _ _))⟩

lemma IsPoly.const_mul {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) (c : ℂ) : IsPoly fun d => c * h d := by
  obtain ⟨m, hm⟩ := hh
  exact ⟨m, hm.const_mul c⟩

lemma IsPoly.neg {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) : IsPoly fun d => -h d := by
  obtain ⟨m, hm⟩ := hh
  exact ⟨m, hm.neg⟩

lemma IsPoly.sub {h g : (Dir → ℝ) → ℂ} (hh : IsPoly h) (hg : IsPoly g) : IsPoly fun d => h d - g d := by
  have := hh.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma IsPoly.mul {h g : (Dir → ℝ) → ℂ} (hh : IsPoly h) (hg : IsPoly g) : IsPoly fun d => h d * g d := by
  obtain ⟨m, hm⟩ := hh
  obtain ⟨m', hm'⟩ := hg
  exact ⟨m + m', hm.mul hm'⟩

lemma isPoly_const (c : ℂ) : IsPoly fun _ => c := ⟨0, isPolyD_const c⟩

lemma isPoly_zero : IsPoly fun _ => (0 : ℂ) := isPoly_const 0

lemma isPoly_coord (b : Dir) : IsPoly fun d => (d b : ℂ) := ⟨1, isPolyD_coord b⟩

lemma isPoly_sum {ι : Type*} (s : Finset ι) {h : ι → (Dir → ℝ) → ℂ} (hh : ∀ i ∈ s, IsPoly (h i)) :
    IsPoly fun d => ∑ i ∈ s, h i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self i s)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

lemma IsPoly.bound {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) : ∃ C M, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ M := by
  obtain ⟨m, hm⟩ := hh
  obtain ⟨C, hC0, hC⟩ := hm.bound
  exact ⟨C, 4 * m, hC0, hC⟩

lemma one_add_norm_sub_le (d u : Dir → ℝ) : 1 + ‖d - u‖ ≤ (1 + ‖d‖) * (1 + ‖u‖) := by
  have := norm_sub_le d u
  nlinarith [norm_nonneg d, norm_nonneg u]

/-- Sums of translates of a polynomial against a kernel with all moments. -/
lemma IsPoly.mom_sum {h : (Dir → ℝ) → ℂ} (hh : IsPoly h) {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) :
    (∀ d, Summable fun z => p z * h (d - u z)) ∧ IsPoly fun d => ∑' z, p z * h (d - u z) := by
  obtain ⟨C, M, hC0, hC⟩ := hh.bound
  have hs : ∀ d, Summable fun z => p z * h (d - u z) := fun d =>
    hp.summable (A := C * (1 + ‖d‖) ^ M) (M := M) fun z => (hC _).trans (by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_sub_le d (u z)) M) hC0)
  obtain ⟨m, hm⟩ := hh
  exact ⟨hs, m, isPolyD_tsum (fun z => (hm.comp_sub (u z)).const_mul (p z)) hs⟩

/-! ## Equality modulo polynomials -/

/-- `F = H + (polynomial)` on `L`. -/
def EqP (L : Set (Dir → ℝ)) (F H : (Dir → ℝ) → ℂ) : Prop := ∃ h, IsPoly h ∧ ∀ d ∈ L, F d = H d + h d

variable {L L' : Set (Dir → ℝ)}

lemma EqP.refl (F : (Dir → ℝ) → ℂ) : EqP L F F := ⟨_, isPoly_zero, fun d _ => by simp⟩

lemma EqP.of_eq {F H : (Dir → ℝ) → ℂ} (h : ∀ d ∈ L, F d = H d) : EqP L F H :=
  ⟨_, isPoly_zero, fun d hd => by simp [h d hd]⟩

lemma EqP.of_poly {F H : (Dir → ℝ) → ℂ} (h : IsPoly fun d => F d - H d) : EqP L F H :=
  ⟨_, h, fun d _ => by ring⟩

lemma EqP.symm {F H : (Dir → ℝ) → ℂ} (h : EqP L F H) : EqP L H F := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.neg, fun d hd => by simp only [e d hd]; ring⟩

lemma EqP.trans {F G H : (Dir → ℝ) → ℂ} (h1 : EqP L F G) (h2 : EqP L G H) : EqP L F H := by
  obtain ⟨g, hg, e⟩ := h1
  obtain ⟨g', hg', e'⟩ := h2
  exact ⟨_, hg'.add hg, fun d hd => by simp only [e d hd, e' d hd]; ring⟩

lemma EqP.add {F G F' G' : (Dir → ℝ) → ℂ} (h1 : EqP L F G) (h2 : EqP L F' G') :
    EqP L (fun d => F d + F' d) (fun d => G d + G' d) := by
  obtain ⟨g, hg, e⟩ := h1
  obtain ⟨g', hg', e'⟩ := h2
  exact ⟨_, hg.add hg', fun d hd => by simp only [e d hd, e' d hd]; ring⟩

lemma EqP.const_mul {F G : (Dir → ℝ) → ℂ} (h : EqP L F G) (c : ℂ) :
    EqP L (fun d => c * F d) (fun d => c * G d) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.const_mul c, fun d hd => by simp only [e d hd]; ring⟩

lemma EqP.mono {F G : (Dir → ℝ) → ℂ} (h : EqP L F G) (hL : L' ⊆ L) : EqP L' F G := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g, hg, fun d hd => e d (hL hd)⟩

lemma EqP.sum {ι : Type*} (s : Finset ι) {F G : ι → (Dir → ℝ) → ℂ} (h : ∀ i ∈ s, EqP L (F i) (G i)) :
    EqP L (fun d => ∑ i ∈ s, F i d) (fun d => ∑ i ∈ s, G i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EqP.refl (L := L) (fun _ => (0 : ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## The rules -/

variable {χ : ℝ → ℝ}

/-- **(E4)** -/
lemma eqP_ext_mono (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {n n' : ℕ}
    (han : 0 < a + n + 4) (han' : 0 < a + n' + 4) : EqP L (ext χ n σ) (ext χ n' σ) := by
  rcases le_total n n' with h | h
  · exact EqP.of_poly ⟨n', isPolyD_ext_sub hχ hσ h han⟩
  · exact (EqP.of_poly ⟨n, isPolyD_ext_sub hχ hσ h han'⟩).symm

/-! ## Symbols -/

lemma symb_eq_gS (p : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) : symb p u = Lib.Torus.gS p u := by
  funext k
  simp only [symb, Lib.Torus.gS, Lib.Torus.ph]
  refine tsum_congr fun z => ?_
  rw [mul_comm]
  rfl

lemma Mom.hc {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (M : ℕ) :
    Summable fun z => ‖p z‖ * ‖u z‖ ^ M :=
  (hp M).of_nonneg_of_le (fun _ => by positivity) fun z =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) M) (norm_nonneg _)

lemma Mom.mul_coord {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (a : Dir) :
    Mom (fun z => p z * (u z a : ℂ)) u := fun M =>
  (hp (M + 1)).of_nonneg_of_le (fun _ => by positivity) fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ]
    have : |u z a| ≤ 1 + ‖u z‖ := by
      have := norm_le_pi_norm (u z) a; rw [Real.norm_eq_abs] at this; linarith
    calc ‖p z‖ * |u z a| * (1 + ‖u z‖) ^ M ≤ ‖p z‖ * (1 + ‖u z‖) * (1 + ‖u z‖) ^ M := by gcongr
      _ = _ := by ring

lemma contDiff_symb {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) : ContDiff ℝ ∞ (symb p u) := by
  rw [symb_eq_gS]
  exact Lib.Torus.contDiff_gS p u hp.hc

/-- `symb(p u_a) = i∂_a p̂`. -/
lemma symb_mul_coord {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (a : Dir) (k : Dir → ℝ) :
    symb (fun z => p z * (u z a : ℂ)) u k = I * pd a (symb p u) k := by
  have h := Lib.Torus.iteratedFDeriv_gS_apply p u hp.hc 1 k (fun _ => Pi.single a 1)
  rw [iteratedFDeriv_one_apply] at h
  simp only [pd, symb_eq_gS]
  rw [h, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Lib.Torus.Ld_single, Lib.Torus.ph, pow_one]
  have : I * (-I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  linear_combination (-(Complex.exp (-(I * (Lib.Torus.Ld (u z) k : ℂ))) * p z * (u z a : ℂ))) * this

end YMFlow.M3.Proofs.Kernels
