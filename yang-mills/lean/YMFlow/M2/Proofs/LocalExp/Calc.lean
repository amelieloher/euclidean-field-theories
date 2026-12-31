module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Torus.Torus07

/-!
# p.local, the remark 04:345: calculus

* `coeff_zero_of_small`: a polynomial which is `o(x^p)` along `x → 0⁺` has no coefficient of order
  `≤ p`;
* `iteratedDeriv_eq_zero_of_bound`: a smooth function of one variable with `|f(r)| ≤ C r^{n+1}` for
  small `r > 0` has `f^{(n)}(0) = 0` (Taylor's theorem, `taylor_isLittleO`);
* `polarize`: a symmetric multilinear map which vanishes on the diagonal vanishes
  (`ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal`);
* `evalFin_derivForm`: the form `D^lG(1)` evaluated on finitely supported fields is the iterated
  derivative of the chart at `0` applied to their restrictions to `X`.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ}

/-- If `|Σ_{i≤D} d_i x^i| ≤ ε x^p` for every `ε > 0` at arbitrarily small `x > 0`, then `d_k = 0`
for `k ≤ p`. -/
theorem coeff_zero_of_small (d : ℕ → ℝ) (D p : ℕ) (hpD : p ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ x : ℝ, 0 < x ∧ x < η ∧
      |∑ i ∈ Finset.range (D + 1), d i * x ^ i| ≤ ε * x ^ p) :
    ∀ k, k ≤ p → d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  set S := ∑ i ∈ Finset.range (D + 1), |d i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : ∀ ε x : ℝ, 0 < x → x ≤ 1 →
      |∑ i ∈ Finset.range (D + 1), d i * x ^ i| ≤ ε * x ^ p → |d k| ≤ ε + S * x := by
    intro ε x hx0 hx1 hb
    have hterm : ∀ i ∈ Finset.range (D + 1),
        |d i * x ^ i - (if i = k then d k * x ^ k else 0)| ≤ |d i| * x ^ (k + 1) := by
      intro i _
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [ih i hik (by omega), if_neg hik.ne]
        simp only [zero_mul, sub_zero, abs_zero]
        positivity
      · subst hik
        simp only [if_true, sub_self, abs_zero]
        positivity
      · rw [if_neg hik.ne', sub_zero, abs_mul, abs_of_pos (pow_pos hx0 i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hik) (abs_nonneg _)
    have hsum : |∑ i ∈ Finset.range (D + 1), d i * x ^ i - d k * x ^ k| ≤ S * x ^ (k + 1) := by
      have hk' : k ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
      have hsplit : d k * x ^ k =
          ∑ i ∈ Finset.range (D + 1), (if i = k then d k * x ^ k else 0) := by
        rw [Finset.sum_ite_eq' _ k]
        simp [hk']
      rw [hsplit, ← Finset.sum_sub_distrib, hSdef, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    have hε : 0 ≤ ε := by
      by_contra hneg
      push Not at hneg
      have : ε * x ^ p < 0 := mul_neg_of_neg_of_pos hneg (pow_pos hx0 p)
      linarith [abs_nonneg (∑ i ∈ Finset.range (D + 1), d i * x ^ i)]
    have hpk : x ^ p ≤ x ^ k := pow_le_pow_of_le_one hx0.le hx1 hk
    have htri := abs_sub_abs_le_abs_sub (d k * x ^ k) (∑ i ∈ Finset.range (D + 1), d i * x ^ i)
    rw [abs_sub_comm] at htri
    have h1 : |d k| * x ^ k ≤ (ε + S * x) * x ^ k := by
      rw [abs_mul, abs_of_pos (pow_pos hx0 k)] at htri
      have e1 : (ε + S * x) * x ^ k = ε * x ^ k + S * x ^ (k + 1) := by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hpk hε
      linarith
    exact le_of_mul_le_mul_right h1 (pow_pos hx0 k)
  by_contra hne
  have hdk : 0 < |d k| := abs_pos.2 hne
  obtain ⟨x, hx0, hxη, hb⟩ := h (|d k| / 3) (by positivity) (min 1 (|d k| / (3 * (S + 1))))
    (lt_min one_pos (by positivity))
  have hx1 : x ≤ 1 := (hxη.trans_le (min_le_left _ _)).le
  have h2 := key _ x hx0 hx1 hb
  have h3 : x < |d k| / (3 * (S + 1)) := hxη.trans_le (min_le_right _ _)
  have h4 : 3 * (S + 1) * x < |d k| := by
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  nlinarith

/-- A smooth function of one variable with `|f(r)| ≤ C r^{n+1}` for `0 < r < δ` has
`f^{(n)}(0) = 0`. -/
theorem iteratedDeriv_eq_zero_of_bound (f : ℝ → ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0) (C δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ r : ℝ, 0 < r → r < δ → |f r| ≤ C * r ^ (n + 1)) : iteratedDeriv n f 0 = 0 := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := (n : WithTop ℕ∞))
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  set δ' := ρ / 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set s := Set.Icc (0 : ℝ) δ' with hs
  have hsu : s ⊆ u := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have h0s : (0 : ℝ) ∈ s := ⟨le_rfl, hδ'0.le⟩
  have ht := taylor_isLittleO (convex_Icc 0 δ') h0s (hfu.mono hsu)
  set d : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f s 0 with hd
  have hT : ∀ x, taylorWithinEval f n s 0 x = ∑ k ∈ Finset.range (n + 1), d k * x ^ k := by
    intro x
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hd, sub_zero, smul_eq_mul]
    ring
  have hz := coeff_zero_of_small d n n le_rfl ?_ n le_rfl
  · have hdn : iteratedDerivWithin n f s 0 = 0 := by
      simp only [hd] at hz
      have : (n.factorial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne')
      exact (mul_eq_zero.1 hz).resolve_left this
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ'0)
      (hf.of_le (by exact_mod_cast le_top)) h0s]
    exact hdn
  intro ε hε η hη
  have h1 := ht.def (c := ε / 2) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ρ', hρ', h2⟩ := h1
  set x := min (min (ρ' / 2) (η / 2)) (min (δ' / 2) (min (δ / 2) (ε / (2 * (|C| + 1))))) with hx
  have hx0 : 0 < x := by
    simp only [hx, lt_min_iff]
    refine ⟨⟨by positivity, by positivity⟩, by positivity, by positivity, by positivity⟩
  have hxρ : x < ρ' := by
    have : x ≤ ρ' / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hxη : x < η := by
    have : x ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hxδ' : x ≤ δ' := by
    have : x ≤ δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hxδ : x < δ := by
    have : x ≤ δ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hxε : x ≤ ε / (2 * (|C| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨x, hx0, hxη, ?_⟩
  have hxs : x ∈ s := ⟨hx0.le, hxδ'⟩
  have h3 := h2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxρ) hxs
  rw [hT, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos (pow_pos hx0 n)] at h3
  have h4 := hb x hx0 hxδ
  have h5 : C * x ^ (n + 1) ≤ ε / 2 * x ^ n := by
    have e1 : C * x ^ (n + 1) = (C * x) * x ^ n := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos hx0 n).le
    have : |C| * x ≤ |C| * (ε / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left hxε (abs_nonneg C)
    have : |C| * (ε / (2 * (|C| + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg C]
    nlinarith [le_abs_self C]
  have h6 := abs_sub_abs_le_abs_sub (∑ k ∈ Finset.range (n + 1), d k * x ^ k) (f x)
  rw [abs_sub_comm] at h6
  linarith

/-- A symmetric continuous multilinear map which vanishes on the diagonal is zero. -/
theorem polarize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → E), T (v ∘ σ) = T v)
    (hdiag : ∀ b : E, T (fun _ => b) = 0) : T = 0 := by
  ext v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : v = fun _ => (0 : E) := funext fun i => i.elim0
    simpa [hv] using hdiag 0
  have h := T.iteratedFDeriv_comp_diagonal 0 v
  have h0 : (fun x : E => T (fun _ => x)) = fun _ => (0 : ℝ) := funext hdiag
  rw [h0, iteratedFDeriv_const_of_ne hn.ne' (0 : ℝ)] at h
  simp only [zero_apply] at h ⊢
  have h1 : ∀ σ : Equiv.Perm (Fin n), T (fun i => v (σ i)) = T v := fun σ => hsym σ v
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  exact (mul_eq_zero.1 h.symm).resolve_left hf

/-- `D^lG(1)` on finitely supported fields: the iterated derivative of the chart at `0` applied to the
restrictions of the fields to `X`. -/
theorem evalFin_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (A : Fin l → (Link ℤ →₀ Lie N)) :
    (derivForm G X l).evalFin A =
      iteratedFDeriv ℝ l (chart G X 1) 0 (fun i => fun e : X => A i e) := by
  classical
  rw [YMFlow.Lib.Gaussian.evalFin_eq_tsum]
  have hv : (fun i => fun e : X => A i e) = fun i => ∑ e : X, Pi.single e (A i e) := by
    funext i
    exact (Finset.univ_sum_single _).symm
  rw [hv, ContinuousMultilinearMap.map_sum]
  have hinj : Function.Injective fun (f : Fin l → X) (i : Fin l) => (f i).1 :=
    fun f g h => funext fun i => Subtype.ext (congrFun h i)
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Fin l → X)).map ⟨_, hinj⟩)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact YMFlow.Lib.Torus.derivForm_apply_sub G X f (fun s => A s (f s))
  · intro es hes
    have hn : ¬ ∀ i, es i ∈ X := by
      intro h
      apply hes
      rw [Finset.mem_map]
      exact ⟨fun i => ⟨es i, h i⟩, Finset.mem_univ _, rfl⟩
    rw [YMFlow.Lib.Laplace.derivForm_vanish G X es (by simpa using hn)]
    rfl

/-- If the form `D^lG(1)` vanishes, so does the iterated derivative of the chart at `0`. -/
theorem iteratedFDeriv_eq_zero_of_derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ)
    (h : derivForm G X l = 0) : iteratedFDeriv ℝ l (chart G X 1) 0 = 0 := by
  classical
  ext v
  have hv : v = fun i => ∑ e : X, Pi.single e (v i e) := by
    funext i
    exact (Finset.univ_sum_single _).symm
  rw [hv, ContinuousMultilinearMap.map_sum, zero_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  have := YMFlow.Lib.Torus.derivForm_apply_sub G X f (fun s => v s (f s))
  rw [h] at this
  exact this.symm

end YMFlow.M2.Proofs.LocalExp
