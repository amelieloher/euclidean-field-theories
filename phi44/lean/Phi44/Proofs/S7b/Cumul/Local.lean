module

public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local estimates for tensor entries and scalar differences

The rate is (r/(16(k+1))), as at lines 1335 and 1361 of the paper.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {M : ℕ} [NeZero M]

private theorem local_growth_nonneg (q N : ℝ) (u : TorusSite M) (φ : TorusField M) :
    0 ≤ localGrowth q N u φ :=
  sum_nonneg fun _ _ => Real.exp_nonneg _

/-- The factor left for the weight after paying for recentering and summation over derivatives. -/
@[expose] public noncomputable def cumulantWeightAt (r : ℝ) (w : TorusField M)
    (u : TorusSite M) : ℝ :=
  ∑ a, w a * Real.exp (-(r / 2) * torusDist u a)

private theorem local_growth_at_center (q N : ℝ) (u : TorusSite M) (φ : TorusField M) :
    Real.exp ((N + 1) * |φ u|) ≤ localGrowth q N u φ := by
  have h := single_le_sum (f := fun z => Real.exp (-q * torusDist u z + (N + 1) * |φ z|))
    (fun z _ => Real.exp_nonneg _) (mem_univ u)
  simpa only [localGrowth, coercive_dist_self, mul_zero, zero_add] using h

/-- An index at the centre anchors the envelope. Two powers of the derivative
weight leave one exponential for the sum over derivative sites. -/
private theorem cumulant_local_envelope {m : ℕ} (X : Fin m → TorusSite M)
    (u : TorusSite M) (hu : ∃ j, X j = u) (v : TorusSite M) (hv : ∃ j, X j = v)
    (d : ℝ) (hD : ∀ a, d ≤ (m + 1 : ℝ) * ∑ j, torusDist a (X j))
    {r q N : ℝ} (hq : 0 ≤ q) (hN : 1 ≤ N)
    (hrp : 0 < r / 2) (hr : (m + 6 : ℝ) * q ≤ r / 2) {w : TorusField M} (hw : ∀ a, 0 ≤ w a)
    (φ ψ : TorusField M) (hψ : ∀ a, |ψ a| ≤ |φ a|) :
    Real.exp (2 * q * torusDist u v) * ((|φ u| + 1) * envGrowth r w X (N • ψ)) ≤
      (1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
        cumulantWeightAt r w u * localGrowth q N u φ := by
  let L (a : TorusSite M) := ∑ j, torusDist a (X j)
  have hL a : 0 ≤ L a := sum_nonneg fun _ _ => coercive_dist_nonneg _ _
  have hindex {x : TorusSite M} (hx : ∃ j, X j = x) (a : TorusSite M) :
      torusDist a x ≤ L a := by
    obtain ⟨j, rfl⟩ := hx
    exact single_le_sum (f := fun i => torusDist a (X i))
      (fun i _ => coercive_dist_nonneg _ _) (mem_univ j)
  have hrate : q ≤ r / 2 := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have hplus : |φ u| + 1 ≤ Real.exp |φ u| := Real.add_one_le_exp _
  have hg (z : TorusSite M) :
      Real.exp (|φ u| + N * |ψ z|) ≤
        Real.exp ((N + 1) * |φ z|) + Real.exp ((N + 1) * |φ u|) := by
    have hNz := mul_le_mul_of_nonneg_left (hψ z) (by linarith : 0 ≤ N)
    rcases le_total |φ u| |φ z| with h | h
    · exact (Real.exp_le_exp.mpr (by nlinarith only [hNz, h])).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have hh := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ N)
      exact (Real.exp_le_exp.mpr (by nlinarith only [hNz, hh])).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))
  let P (a : TorusSite M) := Real.exp (-q * d) * Real.exp (-(r / 2) * torusDist u a)
  have hdecay a z :
      Real.exp (2 * q * torusDist u v - r * L a - r * torusDist a z) ≤
        P a * Real.exp (-q * torusDist u z) * Real.exp (-(r / 2) * torusDist a z) := by
    simp only [P, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (hD a) hq
    change q * d ≤ q * ((↑m + 1) * L a) at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hindex hu a) (show 0 ≤ r / 2 + 3 * q by linarith)
    rw [coercive_dist_comm a u] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hindex hv a) (show 0 ≤ 2 * q by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (coercive_dist_triangle u a z) hq
    have h₅ := mul_le_mul_of_nonneg_left (coercive_dist_triangle u a v) (show 0 ≤ 2 * q by positivity)
    have h₆ := mul_le_mul_of_nonneg_right hr (hL a)
    have h₇ := mul_le_mul_of_nonneg_right hrate (coercive_dist_nonneg a z)
    have h₈ := mul_nonneg hq (hL a)
    nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  have hkernel (a z : TorusSite M) : Real.exp (-(r / 2) * torusDist a z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (coercive_dist_nonneg _ _))
  have hker (z : TorusSite M) : Real.exp (-q * torusDist u z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (coercive_dist_nonneg _ _))
  have hterm a z :
      Real.exp (2 * q * torusDist u v) * ((|φ u| + 1) *
        (Real.exp (-r * L a) * Real.exp (-r * torusDist a z + |(N • ψ) z|))) ≤
      P a * (Real.exp (-q * torusDist u z + (N + 1) * |φ z|) +
        Real.exp (-(r / 2) * torusDist a z) * Real.exp ((N + 1) * |φ u|)) := by
    calc
      _ ≤ Real.exp (2 * q * torusDist u v - r * L a - r * torusDist a z) *
          Real.exp (|φ u| + N * |ψ z|) := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ N by linarith),
          Real.exp_add]
        calc
          _ ≤ Real.exp (2 * q * torusDist u v) * (Real.exp |φ u| *
              (Real.exp (-r * L a) * (Real.exp (-r * torusDist a z) * Real.exp (N * |ψ z|)))) := by
            gcongr
          _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ (P a * Real.exp (-q * torusDist u z) * Real.exp (-(r / 2) * torusDist a z)) *
          (Real.exp ((N + 1) * |φ z|) + Real.exp ((N + 1) * |φ u|)) :=
        mul_le_mul (hdecay a z) (hg z) (Real.exp_nonneg _) (by dsimp [P]; positivity)
      _ ≤ _ := by
        rw [Real.exp_add, mul_add, mul_add]
        apply add_le_add
        · calc
            _ = (P a * (Real.exp (-q * torusDist u z) * Real.exp ((N + 1) * |φ z|))) *
                Real.exp (-(r / 2) * torusDist a z) := by ring
            _ ≤ _ := mul_le_of_le_one_right (by dsimp [P]; positivity) (hkernel a z)
        · calc
            _ = (P a * (Real.exp (-(r / 2) * torusDist a z) * Real.exp ((N + 1) * |φ u|))) *
                Real.exp (-q * torusDist u z) := by ring
            _ ≤ _ := mul_le_of_le_one_right (by dsimp [P]; positivity) (hker z)
  have hsum a :
      ∑ z, (Real.exp (-q * torusDist u z + (N + 1) * |φ z|) +
        Real.exp (-(r / 2) * torusDist a z) * Real.exp ((N + 1) * |φ u|)) ≤
        (1 + convexExpMass (r / 2)) * localGrowth q N u φ := by
    simp only [sum_add_distrib, ← sum_mul, add_mul, one_mul]
    simp only [localGrowth, add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul (convex_sum_exp _ hrp _) (by simpa only [localGrowth, add_mul, one_mul] using local_growth_at_center q N u φ)
      (Real.exp_nonneg _) (convexExpMass_pos hrp).le)
  calc
    _ = ∑ a, w a * ∑ z, (Real.exp (2 * q * torusDist u v) * ((|φ u| + 1) *
        (Real.exp (-r * L a) * Real.exp (-r * torusDist a z + |(N • ψ) z|)))) := by
      unfold envGrowth
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
      simp only [L, mul_sum]
      ring
    _ ≤ ∑ a, w a * (P a * ((1 + convexExpMass (r / 2)) * localGrowth q N u φ)) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw a)
      refine (sum_le_sum fun z _ => hterm a z).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum a) (by dsimp [P]; positivity)
    _ = (1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
        cumulantWeightAt r w u * localGrowth q N u φ := by
      unfold cumulantWeightAt
      simp only [sum_mul, mul_sum]
      congr 1
      funext a
      dsimp only [P]
      ring

private theorem cumulant_radius_le {n : ℕ} (X : Fin n → TorusSite M)
    (i : Fin n) (a : TorusSite M) :
    (∑ j, torusDist (X i) (X j)) ≤ (n + 1 : ℝ) * ∑ j, torusDist a (X j) := by
  calc
    _ ≤ ∑ j, (torusDist (X i) a + torusDist a (X j)) :=
      sum_le_sum fun j _ => coercive_dist_triangle _ _ _
    _ = (n : ℝ) * torusDist a (X i) + ∑ j, torusDist a (X j) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        coercive_dist_comm (X i) a]
    _ ≤ _ := by
      have hh := single_le_sum (f := fun j => torusDist a (X j))
        (fun j _ => coercive_dist_nonneg _ _) (mem_univ i)
      have := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)
      linarith

private theorem cumulant_local_rate {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ k + 1)
    {r : ℝ} (hr : 0 < r) : (m + 6 : ℝ) * (r / (16 * (k + 1))) ≤ r / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k + 1 := by exact_mod_cast hm
  have hd : (0 : ℝ) < 16 * (k + 1) := by positivity
  apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
  rw [show (m + 6 : ℝ) * (r / (16 * (k + 1))) * 2 =
    ((2 * (m + 6)) * r) / (16 * (k + 1)) by ring]
  apply (div_le_iff₀ hd).2
  have hh : (2 : ℝ) * (m + 6) ≤ 16 * (k + 1) := by linarith
  exact mul_le_mul_of_nonneg_right hh hr.le |>.trans_eq (mul_comm _ _)

private theorem local_derivative_sum {r q N d s : ℝ} (hr : 0 < r / 2) (hq : 0 < q)
    {w : TorusField M} {f : TorusField M → ℝ} {u : TorusSite M}
    (hs : 0 ≤ s) (hw : ∀ a, 0 ≤ w a) (hf : Differentiable ℝ f)
    (hval : ∀ φ, |f φ| ≤ s * ((1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
      cumulantWeightAt r w u * localGrowth q N u φ))
    (hder : ∀ φ v, Real.exp (2 * q * torusDist u v) *
        |fderiv ℝ f φ (Pi.single v 1)| ≤
      s * ((1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
        cumulantWeightAt r w u * localGrowth q N u φ)) :
    IsLocalFunction q N u
      ((1 + convexExpMass q) * (1 + convexExpMass (r / 2)) * s *
        Real.exp (-q * d) * cumulantWeightAt r w u) f := by
  refine ⟨hf, fun φ => ?_⟩
  let B := s * ((1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
    cumulantWeightAt r w u * localGrowth q N u φ)
  have hW : 0 ≤ cumulantWeightAt r w u := sum_nonneg fun a _ => mul_nonneg (hw a) (Real.exp_nonneg _)
  have hB : 0 ≤ B := by
    have := (convexExpMass_pos hr).le
    have := local_growth_nonneg q N u φ
    dsimp only [B]
    positivity
  have hv v : Real.exp (q * torusDist v u) * |fderiv ℝ f φ (Pi.single v 1)| ≤
      Real.exp (-q * torusDist u v) * B := by
    rw [coercive_dist_comm v u]
    have h := mul_le_mul_of_nonneg_left (hder φ v) (Real.exp_nonneg (-q * torusDist u v))
    rw [← mul_assoc, ← Real.exp_add, show -q * torusDist u v + 2 * q * torusDist u v =
      q * torusDist u v by ring] at h
    exact h
  calc
    _ ≤ B + ∑ v, Real.exp (-q * torusDist u v) * B :=
      add_le_add (hval φ) (sum_le_sum fun v _ => hv v)
    _ ≤ B + convexExpMass q * B := by
      rw [← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (convex_sum_exp q hq u) hB)
    _ = _ := by dsimp only [B]; ring

/-- An indexed tensor entry is local at any of its index sites. -/
public theorem cumulant_indexed_local {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    {r N s : ℝ} (hr : 0 < r) (hN : 1 ≤ N) {w : TorusField M}
    (hw : ∀ a, 0 ≤ w a) {F : TorusField M → (Fin n → TorusSite M) → ℝ}
    (hF : IsLocalFactor r N s w F) (X : Fin n → TorusSite M) (i : Fin n) :
    let q := r / (16 * (k + 1))
    IsLocalFunction q N (X i)
      ((1 + convexExpMass q) * (1 + convexExpMass (r / 2)) * s *
        Real.exp (-q * ∑ j, torusDist (X i) (X j)) * cumulantWeightAt r w (X i))
      (fun φ => F φ X) := by
  dsimp only
  let q := r / (16 * (↑k + 1))
  have hq : 0 < q := by dsimp only [q]; positivity
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  let u := X i
  let d := ∑ j, torusDist u (X j)
  have henv {m : ℕ} (X' : Fin m → TorusSite M) (v : TorusSite M)
      (hm : m ≤ k + 1) (hu : ∃ j, X' j = u) (hv : ∃ j, X' j = v)
      (hd : ∀ a, d ≤ (m + 1 : ℝ) * ∑ j, torusDist a (X' j)) (φ : TorusField M) :
      Real.exp (2 * q * torusDist u v) * (s * envGrowth r w X' (N • φ)) ≤
        s * ((1 + convexExpMass (r / 2)) * Real.exp (-q * d) *
          cumulantWeightAt r w u * localGrowth q N u φ) := by
    have h := cumulant_local_envelope X' u hu v hv d hd hq.le hN
      (by positivity) (cumulant_local_rate hk hm hr) hw φ φ (fun _ => le_rfl)
    calc
      _ ≤ s * (Real.exp (2 * q * torusDist u v) *
          ((|φ u| + 1) * envGrowth r w X' (N • φ))) := by
        have hE : 0 ≤ envGrowth r w X' (N • φ) :=
          sum_nonneg fun a _ => mul_nonneg (mul_nonneg (hw a) (Real.exp_nonneg _))
            (sum_nonneg fun _ _ => Real.exp_nonneg _)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hE (by linarith only [abs_nonneg (φ u)]))
          (Real.exp_nonneg _)) hF.nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left h hF.nonneg
  apply local_derivative_sum (q := q) (d := d) (u := u) (by positivity) hq hF.nonneg hw
    (hF.differentiable X)
  · intro φ
    let Z : Fin 0 → TorusSite M := Fin.elim0
    let X' := Fin.append Z X
    have hx : ∀ j, X' (Fin.natAdd 0 j) = X j := Fin.append_right Z X
    have hd a : d ≤ ((0 + n : ℕ) + 1 : ℝ) * ∑ j, torusDist a (X' j) := by
      rw [Fin.sum_univ_add]
      simpa only [hx, Fin.sum_univ_zero, zero_add] using cumulant_radius_le X i a
    have h := hF.bound 0 (by rw [ite_eq_right hn0]; exact Or.inl rfl) φ Z X
    rw [derivEntry, iteratedFDeriv_zero_apply] at h
    have hh := henv X' u (by omega) ⟨_, hx i⟩ ⟨_, hx i⟩ hd φ
    exact h.trans (by simpa only [coercive_dist_self, mul_zero, Real.exp_zero, one_mul] using hh)
  · intro φ v
    let Z : Fin 1 → TorusSite M := fun _ => v
    let X' := Fin.append Z X
    have hx : ∀ j, X' (Fin.natAdd 1 j) = X j := Fin.append_right Z X
    have hz : X' (Fin.castAdd n 0) = v := Fin.append_left Z X 0
    have hd a : d ≤ ((1 + n : ℕ) + 1 : ℝ) * ∑ j, torusDist a (X' j) := by
      rw [Fin.sum_univ_add]
      simp only [hx, hz, Fin.sum_univ_one, Nat.cast_add, Nat.cast_one]
      have h := cumulant_radius_le X i a
      have hL : 0 ≤ ∑ j, torusDist a (X j) :=
        sum_nonneg fun _ _ => coercive_dist_nonneg _ _
      have hv := coercive_dist_nonneg a v
      exact h.trans (by nlinarith only [hL, hv, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv])
    have h := hF.bound 1 (by rw [ite_eq_right hn0]; exact Or.inr rfl) φ Z X
    rw [derivEntry, iteratedFDeriv_one_apply] at h
    exact (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans
      (henv X' v (by omega) ⟨_, hx i⟩ ⟨_, hz⟩ hd φ)

private noncomputable def restrictField (S : Finset (TorusSite M)) :
    TorusField M →L[ℝ] TorusField M :=
  ContinuousLinearMap.pi fun a => if a ∈ S then ContinuousLinearMap.proj a else 0

omit [NeZero M] in
private theorem restrictField_apply (S : Finset (TorusSite M)) (φ : TorusField M)
    (a : TorusSite M) : restrictField S φ a = if a ∈ S then φ a else 0 := by
  classical
  by_cases ha : a ∈ S <;> simp [restrictField, ha]

omit [NeZero M] in
private theorem restrictField_abs (S : Finset (TorusSite M)) (φ : TorusField M) (a : TorusSite M) :
    |restrictField S φ a| ≤ |φ a| := by
  classical
  rw [restrictField_apply]
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (φ a)

omit [NeZero M] in
private theorem restrictField_single (S : Finset (TorusSite M)) (v : TorusSite M) :
    restrictField S (Pi.single v 1) = if v ∈ S then Pi.single v 1 else 0 := by
  classical
  ext a
  by_cases h : a = v
  · subst a
    by_cases hv : v ∈ S <;> simp [restrictField_apply, hv]
  · by_cases hv : v ∈ S <;> simp [restrictField_apply, Pi.single_eq_of_ne h, hv]

private theorem scalar_mvt {g : TorusField M → ℝ} (hg : Differentiable ℝ g)
    (φ : TorusField M) (S : Finset (TorusSite M)) (u : TorusSite M) (hu : u ∉ S) :
    ∃ ψ : TorusField M, (∀ a, |ψ a| ≤ |φ a|) ∧
      g (restrictField (insert u S) φ) - g (restrictField S φ) =
        φ u * fderiv ℝ g ψ (Pi.single u 1) := by
  classical
  let ψ (t : ℝ) : TorusField M := restrictField S φ + t • (φ u • Pi.single u 1)
  have he (t : ℝ) : HasDerivAt (fun t => g (ψ t))
      (φ u * fderiv ℝ g (ψ t) (Pi.single u 1)) t := by
    have hh : HasDerivAt ψ (φ u • Pi.single u 1) t := by
      simpa only [ψ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (φ u • Pi.single u 1)
        |>.const_add (restrictField S φ))
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using (hg (ψ t)).hasFDerivAt.comp_hasDerivAt t hh
  have h0 : ψ 0 = restrictField S φ := by simp only [ψ, zero_smul, add_zero]
  have h1 : ψ 1 = restrictField (insert u S) φ := by
    ext a
    by_cases ha : a = u
    · subst a
      simp [ψ, restrictField_apply, hu]
    · simp [ψ, restrictField_apply, ha]
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (f := fun t => g (ψ t))
    (f' := fun t => φ u * fderiv ℝ g (ψ t) (Pi.single u 1))
    (show (0 : ℝ) < 1 by norm_num) ((hg.comp (fun t => by
      dsimp only [ψ]
      fun_prop)).continuous.continuousOn) (fun t _ => he t)
  refine ⟨ψ t, fun a => ?_, ?_⟩
  · by_cases ha : a = u
    · subst a
      simp only [ψ, Pi.add_apply, restrictField_apply, ite_eq_right hu, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, zero_add, abs_mul, abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
    · simpa only [ψ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero, add_zero]
        using restrictField_abs S φ a
  · simpa only [h0, h1, sub_zero, div_one] using ht'.symm

/-- Scalar terms are differences between successive coordinate restrictions. -/
public noncomputable def cumulantScalarPiece (F : TorusField M → ℝ)
    (S : Finset (TorusSite M)) (u : TorusSite M) (φ : TorusField M) : ℝ :=
  F (restrictField (insert u S) φ) - F (restrictField S φ)

private theorem first_partial_differentiable {F : TorusField M → ℝ}
    (hF : Differentiable ℝ (fderiv ℝ F)) (v : TorusSite M) :
    Differentiable ℝ (fun φ => fderiv ℝ F φ (Pi.single v 1)) := by
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single v 1)).differentiable.comp hF

private theorem fderiv_partial {F : TorusField M → ℝ}
    (hF : Differentiable ℝ (fderiv ℝ F)) (u v : TorusSite M) (ψ : TorusField M) :
    fderiv ℝ (fun φ => fderiv ℝ F φ (Pi.single v 1)) ψ (Pi.single u 1) =
      derivEntry 2 F ψ ![u, v] := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single v 1)).hasFDerivAt.comp ψ
    (hF ψ).hasFDerivAt
  have hh := h.fderiv
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hh
  rw [hh, derivEntry, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

/-- Scalar factors are local after taking one coordinate difference. -/
public theorem cumulant_scalar_local {k : ℕ} (hk : 1 ≤ k)
    {r N s : ℝ} (hr : 0 < r) (hN : 1 ≤ N) {w : TorusField M}
    (hw : ∀ a, 0 ≤ w a) {F : TorusField M → (Fin 0 → TorusSite M) → ℝ}
    (hF : IsLocalFactor r N s w F) (S : Finset (TorusSite M)) (u : TorusSite M) (hu : u ∉ S) :
    let q := r / (16 * (k + 1))
    IsLocalFunction q N u
      ((1 + convexExpMass q) * (1 + convexExpMass (r / 2)) * s *
        cumulantWeightAt r w u) (cumulantScalarPiece (fun φ => F φ Fin.elim0) S u) := by
  classical
  dsimp only
  let q := r / (16 * (↑k + 1))
  let G (φ : TorusField M) := F φ Fin.elim0
  let B (φ : TorusField M) := s * ((1 + convexExpMass (r / 2)) * Real.exp (-q * 0) *
    cumulantWeightAt r w u * localGrowth q N u φ)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hG : Differentiable ℝ G := hF.differentiable _
  have hG' : Differentiable ℝ (fderiv ℝ G) := hF.differentiable_fderiv rfl _
  have he {m : ℕ} (X : Fin m → TorusSite M) (v : TorusSite M)
      (hm : m ≤ k + 1) (hx : ∃ j, X j = u) (hv : ∃ j, X j = v)
      (φ ψ : TorusField M) (hψ : ∀ a, |ψ a| ≤ |φ a|) (c : ℝ)
      (hc : 0 ≤ c) (hc' : c ≤ |φ u| + 1)
      (ht : m = 1 ∨ m = 2) :
      Real.exp (2 * q * torusDist u v) * (c * |derivEntry m G ψ X|) ≤ B φ := by
    have hb := hF.bound m (by rw [ite_eq_left (show (0 : ℕ) = 0 from rfl)]; exact ht) ψ X Fin.elim0
    have hh : Fin.append X (Fin.elim0 : Fin 0 → TorusSite M) = X := by
      funext i
      exact Fin.append_left X Fin.elim0 i
    rw [hh] at hb
    have hE : 0 ≤ envGrowth r w X (N • ψ) :=
      sum_nonneg fun a _ => mul_nonneg (mul_nonneg (hw a) (Real.exp_nonneg _))
        (sum_nonneg fun _ _ => Real.exp_nonneg _)
    have hD a : (0 : ℝ) ≤ (m + 1 : ℝ) * ∑ j, torusDist a (X j) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => coercive_dist_nonneg _ _)
    calc
      _ ≤ Real.exp (2 * q * torusDist u v) * (c * (s * envGrowth r w X (N • ψ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc) (Real.exp_nonneg _)
      _ = s * (Real.exp (2 * q * torusDist u v) * (c * envGrowth r w X (N • ψ))) := by ring
      _ ≤ s * (Real.exp (2 * q * torusDist u v) * ((|φ u| + 1) * envGrowth r w X (N • ψ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hE)
          (Real.exp_nonneg _)) hF.nonneg
      _ ≤ B φ := mul_le_mul_of_nonneg_left
        (cumulant_local_envelope X u hx v hv 0 hD hq.le hN (by positivity)
          (cumulant_local_rate hk hm hr) hw φ ψ hψ) hF.nonneg
  have hf : Differentiable ℝ (cumulantScalarPiece G S u) :=
    (hG.comp (restrictField (insert u S)).differentiable).sub
      (hG.comp (restrictField S).differentiable)
  have hval φ : |cumulantScalarPiece G S u φ| ≤ B φ := by
    obtain ⟨ψ, hψ, h⟩ := scalar_mvt hG φ S u hu
    have hh := he (fun _ : Fin 1 => u) u (by omega) ⟨0, rfl⟩ ⟨0, rfl⟩ φ ψ hψ
      |φ u| (abs_nonneg _) (le_add_of_nonneg_right zero_le_one) (Or.inl rfl)
    rw [cumulantScalarPiece, h, abs_mul]
    simpa only [coercive_dist_self, mul_zero, Real.exp_zero, one_mul, derivEntry,
      iteratedFDeriv_one_apply] using hh
  have hder φ v : Real.exp (2 * q * torusDist u v) *
      |fderiv ℝ (cumulantScalarPiece G S u) φ (Pi.single v 1)| ≤ B φ := by
    have hA := (hG (restrictField (insert u S) φ)).hasFDerivAt.comp φ
      (restrictField (insert u S)).hasFDerivAt
    have hB := (hG (restrictField S φ)).hasFDerivAt.comp φ (restrictField S).hasFDerivAt
    have hdiff := (hA.sub hB).fderiv
    change fderiv ℝ (cumulantScalarPiece G S u) φ = _ at hdiff
    rw [hdiff, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, restrictField_single, restrictField_single]
    by_cases hvu : v = u
    · subst v
      rw [ite_eq_left (mem_insert_self _ _), ite_eq_right hu, map_zero, sub_zero]
      have hh := he (fun _ : Fin 1 => u) u (by omega) ⟨0, rfl⟩ ⟨0, rfl⟩ φ
        (restrictField (insert u S) φ) (restrictField_abs _ _) 1 zero_le_one
        (le_add_of_nonneg_left (abs_nonneg _)) (Or.inl rfl)
      simpa only [one_mul, derivEntry, iteratedFDeriv_one_apply] using hh
    · by_cases hv : v ∈ S
      · rw [ite_eq_left (mem_insert_of_mem hv), ite_eq_left hv]
        obtain ⟨ψ, hψ, h⟩ := scalar_mvt (first_partial_differentiable hG' v) φ S u hu
        rw [h, abs_mul, fderiv_partial hG']
        exact he ![u, v] v (by omega) ⟨0, rfl⟩ ⟨1, rfl⟩ φ ψ hψ |φ u| (abs_nonneg _)
          (le_add_of_nonneg_right zero_le_one) (Or.inr rfl)
      · rw [ite_eq_right (by simpa only [mem_insert, not_or] using And.intro hvu hv),
          ite_eq_right hv, map_zero, map_zero, sub_zero, abs_zero, mul_zero]
        have hW : 0 ≤ cumulantWeightAt r w u := sum_nonneg fun a _ =>
          mul_nonneg (hw a) (Real.exp_nonneg _)
        have hC := (convexExpMass_pos (show 0 < r / 2 by positivity)).le
        have hL := local_growth_nonneg q N u φ
        have hs := hF.nonneg
        dsimp only [B]
        positivity
  have h := local_derivative_sum (q := q) (d := 0) (u := u) (by positivity)
    hq hF.nonneg hw hf hval hder
  simpa only [mul_zero, Real.exp_zero, mul_one] using h

/-- The mask preceding a given site in a fixed enumeration. -/
@[expose] public noncomputable def cumulantEarlier (u : TorusSite M) : Finset (TorusSite M) :=
  Finset.univ.filter fun v => (Fintype.equivFin (TorusSite M) v).val <
    (Fintype.equivFin (TorusSite M) u).val

public theorem cumulant_notMem_earlier (u : TorusSite M) : u ∉ cumulantEarlier u := by
  simp only [cumulantEarlier, mem_filter, mem_univ, true_and, lt_irrefl, not_false_eq_true]

/-- Telescoping the coordinate differences gives the scalar factor minus its value at zero. -/
public theorem cumulant_scalar_sum (F : TorusField M → ℝ) (φ : TorusField M) :
    ∑ u, cumulantScalarPiece F (cumulantEarlier u) u φ = F φ - F 0 := by
  classical
  let E := Fintype.equivFin (TorusSite M)
  let S (i : ℕ) : Finset (TorusSite M) := univ.filter fun v => (E v).val < i
  have hS (i : Fin (Fintype.card (TorusSite M))) :
      insert (E.symm i) (S i) = S (i + 1) := by
    ext v
    simp only [S, mem_insert, mem_filter, mem_univ, true_and]
    have he : v = E.symm i ↔ (E v).val = (i : ℕ) := by
      rw [Fin.val_inj]
      exact E.eq_symm_apply
    rw [he]
    omega
  calc
    _ = ∑ i : Fin (Fintype.card (TorusSite M)),
        (F (restrictField (S (i + 1)) φ) - F (restrictField (S i) φ)) := by
      apply Fintype.sum_equiv E
      intro u
      simpa only [E, cumulantScalarPiece, S, Equiv.symm_apply_apply, cumulantEarlier] using
        congrArg (fun T => F (restrictField T φ) - F (restrictField (S (E u)) φ)) (hS (E u))
    _ = F (restrictField (S (Fintype.card (TorusSite M))) φ) - F (restrictField (S 0) φ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => F (restrictField (S (i + 1)) φ) -
        F (restrictField (S i) φ))]
      exact Finset.sum_range_sub (fun i => F (restrictField (S i) φ)) _
    _ = _ := by
      congr 1 <;> congr 1
      · ext a
        simp only [restrictField_apply, S, mem_filter, mem_univ, true_and, (E a).isLt, ite_true]
      · ext a
        simp only [restrictField_apply, S, mem_filter, mem_univ, true_and, Nat.not_lt_zero,
          ite_false, Pi.zero_apply]

end Phi44.Proofs
