module

public import SigmaModel.Statements.Stable.Collision
import SigmaModel.Proofs.Bg.Complex.Roots.Laguerre
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of normalized rotor translates

`RotorTranslateLimit.Stmt`, L6438–L6446. Extract a common subsequence of bounded
site parameters and compute the finite-centre and null-affine limits.
-/

public section

open Filter MvPolynomial Set Topology

namespace SigmaModel
namespace RotorTranslateLimit

noncomputable section

private def CoeffTendsto {σ : Type*} (p : ℕ → MvPolynomial σ ℝ)
    (q : MvPolynomial σ ℝ) : Prop :=
  ∀ a, Tendsto (fun n => (p n).coeff a) atTop (𝓝 (q.coeff a))

private theorem CoeffTendsto.mul {σ : Type*} {p q : ℕ → MvPolynomial σ ℝ}
    {P Q : MvPolynomial σ ℝ} (hp : CoeffTendsto p P) (hq : CoeffTendsto q Q) :
    CoeffTendsto (fun n => p n * q n) (P * Q) := by
  classical
  intro a
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun b _ => (hp b.1).mul (hq b.2)

private theorem CoeffTendsto.smul {σ : Type*} {r : ℕ → ℝ} {s : ℝ}
    {p : ℕ → MvPolynomial σ ℝ} {P : MvPolynomial σ ℝ}
    (hr : Tendsto r atTop (𝓝 s)) (hp : CoeffTendsto p P) :
    CoeffTendsto (fun n => r n • p n) (s • P) := by
  intro a
  simpa only [coeff_smul, smul_eq_mul] using hr.mul (hp a)

private theorem CoeffTendsto.add {σ : Type*} {p q : ℕ → MvPolynomial σ ℝ}
    {P Q : MvPolynomial σ ℝ} (hp : CoeffTendsto p P) (hq : CoeffTendsto q Q) :
    CoeffTendsto (fun n => p n + q n) (P + Q) := by
  intro a
  simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using (hp a).add (hq a)

private theorem CoeffTendsto.sum {σ ι : Type*} (s : Finset ι)
    {p : ι → ℕ → MvPolynomial σ ℝ} {P : ι → MvPolynomial σ ℝ}
    (h : ∀ i ∈ s, CoeffTendsto (p i) (P i)) :
    CoeffTendsto (fun n => ∑ i ∈ s, p i n) (∑ i ∈ s, P i) := by
  intro a
  simp only [coeff_sum]
  exact tendsto_finsetSum _ fun i hi => h i hi a

private theorem CoeffTendsto.pow {σ : Type*} {p : ℕ → MvPolynomial σ ℝ}
    {P : MvPolynomial σ ℝ} (hp : CoeffTendsto p P) (m : ℕ) :
    CoeffTendsto (fun n => p n ^ m) (P ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact fun _ => tendsto_const_nhds
  | succ m ih => simpa only [pow_succ] using ih.mul hp

private theorem CoeffTendsto.prod {σ ι : Type*} (s : Finset ι)
    {p : ι → ℕ → MvPolynomial σ ℝ} {P : ι → MvPolynomial σ ℝ}
    (h : ∀ i ∈ s, CoeffTendsto (p i) (P i)) :
    CoeffTendsto (fun n => ∏ i ∈ s, p i n) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact fun _ => tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def siteNorm {d : ℕ} (a : Fin (d + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ j, a j ^ 2)

private theorem abs_coord_le_siteNorm {d : ℕ} (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    |a j| ≤ siteNorm a := by
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg (a k))).2
  rw [sq_abs]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (a k)) (Finset.mem_univ j)

private theorem siteNorm_scale {d : ℕ} (r : ℝ) (hr : 0 ≤ r) (a : Fin (d + 1) → ℝ) :
    siteNorm (fun j => r * a j) = r * siteNorm a := by
  simp only [siteNorm, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

private theorem lorentzSquare_scale {R : Type*} [CommRing R] {d : ℕ}
    (r : R) (a : Fin (d + 1) → R) :
    lorentzSquare (fun j => r * a j) = r ^ 2 * lorentzSquare a := by
  simp only [lorentzSquare, lorentzPair, mul_mul_mul_comm, ← Finset.mul_sum, mul_sub, pow_two]

private def siteLinear {d : ℕ} (a : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases (2 * a 0) (fun j => -(2 * a j.succ))

private theorem lorentzSquare_siteLinear {d : ℕ} (a : Fin (d + 1) → ℝ) :
    lorentzSquare (siteLinear a) = 4 * lorentzSquare a := by
  have h : lorentzSquare (siteLinear a) = lorentzSquare (fun j => 2 * a j) := by
    simp [lorentzSquare, lorentzPair, siteLinear]
  rw [h, lorentzSquare_scale]
  norm_num

private theorem siteNorm_siteLinear {d : ℕ} (a : Fin (d + 1) → ℝ) :
    siteNorm (siteLinear a) = 2 * siteNorm a := by
  have h : siteNorm (siteLinear a) = siteNorm (fun j => 2 * a j) := by
    simp [siteNorm, Fin.sum_univ_succ, siteLinear]
  rw [h, siteNorm_scale 2 (by norm_num)]

private def siteAffine {V : Type*} {d : ℕ} (i : V) (u : ℝ) (l : Fin (d + 1) → ℝ) :
    RotorPoly V d :=
  C u + ∑ j, C (l j) * X (i, j)

private def siteQuadratic {V : Type*} {d : ℕ} (i : V) (r u : ℝ)
    (v : Fin (d + 1) → ℝ) : RotorPoly V d :=
  siteAffine i u (siteLinear v) + C r * lorentzSquare (fun j => X (i, j))

private theorem shifted_quadratic {V : Type*} {d : ℕ} (i : V) (a : Fin (d + 1) → ℝ) :
    lorentzSquare (fun j => X (i, j) + C (a j)) = siteQuadratic i 1 (lorentzSquare a) a := by
  classical
  unfold siteQuadratic siteAffine lorentzSquare lorentzPair
  rw [Fin.sum_univ_succ]
  simp only [siteLinear, Fin.cases_zero, Fin.cases_succ, map_one, one_mul, map_sub, map_sum,
    map_mul, map_neg]
  have htwo : (C (2 : ℝ) : RotorPoly V d) = 2 := by
    exact map_ofNat C 2
  have h : (∑ j : Fin d, (X (i, j.succ) + C (a j.succ)) * (X (i, j.succ) + C (a j.succ))) =
      (∑ j : Fin d, X (i, j.succ) * X (i, j.succ)) +
        (∑ j : Fin d, (C 2 * C (a j.succ)) * X (i, j.succ)) +
        (∑ j : Fin d, C (a j.succ) * C (a j.succ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [htwo]
      ring
  rw [h]
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [htwo]
  ring

private theorem siteLinear_scale {d : ℕ} (r : ℝ) (v : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    siteLinear (fun k => r * v k) j = r * siteLinear v j := by
  refine Fin.cases ?_ (fun a => ?_) j <;> simp only [siteLinear, Fin.cases_zero, Fin.cases_succ]
  all_goals ring

private theorem siteQuadratic_scale {V : Type*} {d : ℕ} (i : V) (r : ℝ)
    (a : Fin (d + 1) → ℝ) :
    siteQuadratic i r (r * lorentzSquare a) (fun j => r * a j) =
      C r * lorentzSquare (fun j => X (i, j) + C (a j)) := by
  rw [shifted_quadratic]
  simp only [siteQuadratic, siteAffine, siteLinear_scale, map_mul, map_one, one_mul,
    mul_add, Finset.mul_sum, mul_assoc]

private theorem tendsto_siteNorm {d : ℕ} {v : ℕ → Fin (d + 1) → ℝ}
    {v₀ : Fin (d + 1) → ℝ} (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (v₀ j))) :
    Tendsto (fun n => siteNorm (v n)) atTop (𝓝 (siteNorm v₀)) :=
  (tendsto_finsetSum _ fun j _ => (hv j).pow 2).sqrt

private theorem tendsto_lorentzSquare {d : ℕ} {v : ℕ → Fin (d + 1) → ℝ}
    {v₀ : Fin (d + 1) → ℝ} (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (v₀ j))) :
    Tendsto (fun n => lorentzSquare (v n)) atTop (𝓝 (lorentzSquare v₀)) :=
  ((hv 0).mul (hv 0)).sub (tendsto_finsetSum _ fun j _ => (hv j.succ).mul (hv j.succ))

private theorem tendsto_siteQuadratic {V : Type*} {d : ℕ} (i : V)
    {r u : ℕ → ℝ} {v : ℕ → Fin (d + 1) → ℝ} {r₀ u₀ : ℝ} {v₀ : Fin (d + 1) → ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (v₀ j))) :
    CoeffTendsto (fun n => siteQuadratic i (r n) (u n) (v n)) (siteQuadratic i r₀ u₀ v₀) := by
  simp only [siteQuadratic, siteAffine, C_mul']
  refine (.add (.add ?_ (.sum _ fun j _ => ?_)) (.smul hr fun _ => tendsto_const_nhds))
  · simpa only [← C_mul', mul_one] using
      (CoeffTendsto.smul hu (fun _ => tendsto_const_nhds :
        CoeffTendsto (fun _ => (1 : RotorPoly V d)) 1))
  · refine .smul ?_ (fun _ => tendsto_const_nhds)
    refine Fin.cases ?_ (fun j => ?_) j
    · exact tendsto_const_nhds.mul (hv 0)
    · exact (tendsto_const_nhds.mul (hv j.succ)).neg

private def siteLaguerre (d N : ℕ) : Polynomial ℝ :=
  Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N

private theorem siteLaguerre_spec (d N : ℕ) :
    siteLaguerre d N ≠ 0 ∧ (siteLaguerre d N).natDegree = N := by
  obtain ⟨hne, hdeg, _⟩ := Bg.Laguerre.proof ((d + 1 : ℕ) / 2 : ℝ) N (by positivity)
  exact ⟨hne, hdeg⟩

private theorem siteLaguerre_top_ne (d N : ℕ) : (siteLaguerre d N).coeff N ≠ 0 := by
  obtain ⟨hne, hdeg⟩ := siteLaguerre_spec d N
  have hc := Polynomial.leadingCoeff_ne_zero.mpr hne
  rwa [← Polynomial.coeff_natDegree, hdeg] at hc

private theorem aeval_siteLaguerre {V : Type*} {d : ℕ} (N : ℕ) (q : RotorPoly V d) :
    Polynomial.aeval q (siteLaguerre d N) =
      ∑ k ∈ Finset.range (N + 1), C ((siteLaguerre d N).coeff k) * q ^ k := by
  conv_lhs => rw [(siteLaguerre d N).as_sum_range_C_mul_X_pow]
  simp only [(siteLaguerre_spec d N).2, map_sum, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, algebraMap_eq]

private def normalizedSite {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    (r u : ℝ) (v : Fin (d + 1) → ℝ) : RotorPoly V d :=
  ∑ k ∈ Finset.range (N + 1),
    C ((siteLaguerre d N).coeff k * r ^ (N - k)) * siteQuadratic i r u v ^ k

private theorem normalizedSite_scale {V : Type*} {d : ℕ} (i : V) (N : ℕ) (r : ℝ)
    (a : Fin (d + 1) → ℝ) :
    normalizedSite i N r (r * lorentzSquare a) (fun j => r * a j) =
      r ^ N • rotorSiteFactor i N a := by
  let q : RotorPoly V d := lorentzSquare (fun j => X (i, j) + C (a j))
  change normalizedSite i N r (r * lorentzSquare a) (fun j => r * a j) =
    r ^ N • Polynomial.aeval q (siteLaguerre d N)
  rw [aeval_siteLaguerre, ← C_mul', Finset.mul_sum]
  unfold normalizedSite
  rw [siteQuadratic_scale]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : r ^ (N - k) * r ^ k = r ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  change C ((siteLaguerre d N).coeff k * r ^ (N - k)) * (C r * q) ^ k =
    C (r ^ N) * (C ((siteLaguerre d N).coeff k) * q ^ k)
  rw [mul_pow, ← map_pow]
  calc
    _ = C ((siteLaguerre d N).coeff k * (r ^ (N - k) * r ^ k)) * q ^ k := by
      simp only [map_mul, mul_assoc]
    _ = _ := by rw [hpow, mul_comm ((siteLaguerre d N).coeff k), map_mul, mul_assoc]

private theorem normalizedSite_zero {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    (u : ℝ) (v : Fin (d + 1) → ℝ) :
    normalizedSite i N 0 u v =
      (siteLaguerre d N).coeff N • siteAffine i u (siteLinear v) ^ N := by
  unfold normalizedSite
  rw [Finset.sum_eq_single N]
  · simp [siteQuadratic, C_mul']
  · intro k hk hne
    have hlt : k < N := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · simp

private theorem tendsto_normalizedSite {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    {r u : ℕ → ℝ} {v : ℕ → Fin (d + 1) → ℝ} {r₀ u₀ : ℝ} {v₀ : Fin (d + 1) → ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hu : Tendsto u atTop (𝓝 u₀))
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (v₀ j))) :
    CoeffTendsto (fun n => normalizedSite i N (r n) (u n) (v n)) (normalizedSite i N r₀ u₀ v₀) := by
  simp only [normalizedSite, C_mul']
  exact .sum _ fun k _ =>
    .smul (tendsto_const_nhds.mul (hr.pow (N - k))) ((tendsto_siteQuadratic i hr hu hv).pow k)

private theorem rotorSiteFactor_ne_zero {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    (hN : 0 < N) (a : Fin (d + 1) → ℝ) : rotorSiteFactor i N a ≠ 0 := by
  let f : V × Fin (d + 1) → Polynomial ℝ :=
    fun j => (if j.2 = 0 then Polynomial.X else 0) - Polynomial.C (a j.2)
  have hq : aeval f (lorentzSquare (fun j => X (i, j) + C (a j))) = Polynomial.X ^ 2 := by
    simp [lorentzSquare, lorentzPair, f, Fin.succ_ne_zero, pow_two]
  have he : aeval f (rotorSiteFactor i N a) =
      (siteLaguerre d N).comp (Polynomial.X ^ 2) := by
    rw [rotorSiteFactor, ← Polynomial.aeval_algHom_apply, hq, Polynomial.comp_eq_aeval]
    rfl
  intro h
  have hd : ((siteLaguerre d N).comp (Polynomial.X ^ 2)).natDegree = N * 2 := by
    rw [Polynomial.natDegree_comp, (siteLaguerre_spec d N).2, Polynomial.natDegree_X_pow]
  rw [h, map_zero, eq_comm] at he
  rw [he, Polynomial.natDegree_zero] at hd
  omega

private theorem siteAffine_ne_zero {V : Type*} {d : ℕ} (i : V) (u : ℝ)
    (l : Fin (d + 1) → ℝ) (h : |u| + siteNorm l / 2 = 1) : siteAffine i u l ≠ 0 := by
  intro hp
  have hu := congrArg (eval (fun _ : V × Fin (d + 1) => (0 : ℝ))) hp
  have hu₀ : u = 0 := by simpa [siteAffine] using hu
  have hl (j : Fin (d + 1)) : l j = 0 := by
    have hj := congrArg (eval (fun k : V × Fin (d + 1) => if k.2 = j then (1 : ℝ) else 0)) hp
    simpa [siteAffine, hu₀, mul_ite, eq_comm] using hj
  simp [siteNorm, hu₀, hl] at h

private theorem normalizedSite_factor {V : Type*} {d : ℕ} (i : V) (N : ℕ) (hN : 0 < N)
    (r u : ℝ) (v : Fin (d + 1) → ℝ) (hscale : r + |u| + siteNorm v = 1)
    (hnull : lorentzSquare v = r * u) :
    ∃ (s : ℝ) (p : RotorPoly V d), s ≠ 0 ∧ p ≠ 0 ∧ RotorLimitFactor i N p ∧
      normalizedSite i N r u v = s • p := by
  by_cases hr : r = 0
  · subst r
    let l := siteLinear v
    have hnorm : |u| + siteNorm l / 2 = 1 := by
      dsimp [l]
      rw [siteNorm_siteLinear]
      linarith
    have hnull' : lorentzSquare l = 0 := by
      simp [l, lorentzSquare_siteLinear, hnull]
    refine ⟨(siteLaguerre d N).coeff N, siteAffine i u l ^ N, siteLaguerre_top_ne d N,
      pow_ne_zero _ (siteAffine_ne_zero i u l hnorm), ?_, normalizedSite_zero i N u v⟩
    exact Or.inr ⟨u, l, hnull', hnorm, rfl⟩
  · let a : Fin (d + 1) → ℝ := fun j => v j / r
    have hv : (fun j => r * a j) = v := by
      funext j
      dsimp [a]
      field_simp
    have hq : r * lorentzSquare a = u := by
      have he : r ^ 2 * lorentzSquare a = r * u := by
        rw [← lorentzSquare_scale, hv, hnull]
      exact mul_left_cancel₀ hr (by simpa only [pow_two, mul_assoc] using he)
    refine ⟨r ^ N, rotorSiteFactor i N a, pow_ne_zero _ hr, rotorSiteFactor_ne_zero i N hN a,
      Or.inl ⟨a, rfl⟩, ?_⟩
    rw [← hq, ← hv, normalizedSite_scale]

private abbrev SiteParameters (d : ℕ) := ℝ × ℝ × (Fin (d + 1) → ℝ)

-- The coordinates are the reciprocal scale, the scaled constant, and the scaled centre.
private def siteParameters {d : ℕ} (a : Fin (d + 1) → ℝ) : SiteParameters d :=
  let r := (1 + |lorentzSquare a| + siteNorm a)⁻¹
  (r, r * lorentzSquare a, fun j => r * a j)

private theorem siteParameters_relations {d : ℕ} (a : Fin (d + 1) → ℝ) :
    let t := siteParameters a
    0 < t.1 ∧ t.1 + |t.2.1| + siteNorm t.2.2 = 1 ∧
      lorentzSquare t.2.2 = t.1 * t.2.1 := by
  let b := 1 + |lorentzSquare a| + siteNorm a
  have hb : 0 < b := by
    dsimp [b, siteNorm]
    positivity
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  change 0 < b⁻¹ ∧ b⁻¹ + |b⁻¹ * lorentzSquare a| + siteNorm (fun j => b⁻¹ * a j) = 1 ∧
    lorentzSquare (fun j => b⁻¹ * a j) = b⁻¹ * (b⁻¹ * lorentzSquare a)
  refine ⟨hr, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hr, siteNorm_scale _ hr.le]
    calc
      _ = b⁻¹ * b := by dsimp [b]; ring
      _ = 1 := inv_mul_cancel₀ hb.ne'
  · rw [lorentzSquare_scale, pow_two, mul_assoc]

private def parameterBox (d : ℕ) : Set (SiteParameters d) :=
  Icc 0 1 ×ˢ (Icc (-1) 1 ×ˢ univ.pi (fun _ => Icc (-1) 1))

private theorem siteParameters_mem_box {d : ℕ} (a : Fin (d + 1) → ℝ) :
    siteParameters a ∈ parameterBox d := by
  let t := siteParameters a
  obtain ⟨hr, hsum, _⟩ := siteParameters_relations a
  have hv : 0 ≤ siteNorm t.2.2 := Real.sqrt_nonneg _
  change t ∈ parameterBox d
  refine ⟨⟨hr.le, ?_⟩, abs_le.mp ?_, ?_⟩
  · linarith [abs_nonneg t.2.1]
  · linarith
  · intro j _
    exact abs_le.mp ((abs_coord_le_siteNorm t.2.2 j).trans (by linarith [abs_nonneg t.2.1]))

private theorem siteParameters_subsequence {V : Type*} [Fintype V] {d : ℕ}
    (x : ℕ → V × Fin (d + 1) → ℝ) :
    ∃ (φ : ℕ → ℕ) (t : V → SiteParameters d), StrictMono φ ∧
      ∀ i, Tendsto (fun n => siteParameters (fun j => x (φ n) (i, j))) atTop (𝓝 (t i)) := by
  have hb : IsCompact (parameterBox d) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hc : IsCompact (univ.pi fun _ : V => parameterBox d) := isCompact_univ_pi fun _ => hb
  let s : ℕ → V → SiteParameters d := fun n i => siteParameters (fun j => x n (i, j))
  obtain ⟨t, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := s)
    (fun n i _ => siteParameters_mem_box (fun j => x n (i, j)))
  exact ⟨φ, t, hφ, tendsto_pi_nhds.mp ht⟩

private theorem limit_siteParameters {d : ℕ} {a : ℕ → Fin (d + 1) → ℝ}
    {t : SiteParameters d} (ht : Tendsto (fun n => siteParameters (a n)) atTop (𝓝 t)) :
    t.1 + |t.2.1| + siteNorm t.2.2 = 1 ∧ lorentzSquare t.2.2 = t.1 * t.2.1 := by
  have hr := (continuous_fst.tendsto t).comp ht
  have hu := ((continuous_fst.comp continuous_snd).tendsto t).comp ht
  have hc := ((continuous_snd.comp continuous_snd).tendsto t).comp ht
  have hv := tendsto_pi_nhds.mp hc
  refine ⟨tendsto_nhds_unique ((hr.add hu.abs).add (tendsto_siteNorm hv)) ?_,
    tendsto_nhds_unique (tendsto_lorentzSquare hv) ?_⟩
  · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)) using 1
    funext n
    exact (siteParameters_relations (a n)).2.1
  · convert hr.mul hu using 1
    · funext n
      exact (siteParameters_relations (a n)).2.2
    · rfl

private theorem tendsto_site_from_parameters {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    {a : ℕ → Fin (d + 1) → ℝ} {t : SiteParameters d}
    (ht : Tendsto (fun n => siteParameters (a n)) atTop (𝓝 t)) :
    CoeffTendsto (fun n => (siteParameters (a n)).1 ^ N • rotorSiteFactor i N (a n))
      (normalizedSite i N t.1 t.2.1 t.2.2) := by
  have hr := (continuous_fst.tendsto t).comp ht
  have hu := ((continuous_fst.comp continuous_snd).tendsto t).comp ht
  have hv := tendsto_pi_nhds.mp (((continuous_snd.comp continuous_snd).tendsto t).comp ht)
  have he (n : ℕ) :
      normalizedSite i N (siteParameters (a n)).1 (siteParameters (a n)).2.1
        (siteParameters (a n)).2.2 = (siteParameters (a n)).1 ^ N • rotorSiteFactor i N (a n) :=
    normalizedSite_scale i N (siteParameters (a n)).1 (a n)
  simpa only [Function.comp_apply, he] using tendsto_normalizedSite i N hr hu hv

private theorem translate_rotorProduct {V : Type*} [Fintype V] {d : ℕ}
    (N : V → ℕ) (x : V × Fin (d + 1) → ℝ) :
    (rotorProduct N : RotorPoly V d).translate x =
      ∏ i, rotorSiteFactor i (N i) (fun j => x (i, j)) := by
  rw [RotorPoly.translate, rotorProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [rotorSiteFactor, ← Polynomial.aeval_algHom_apply, lorentzSquare, lorentzPair]

private theorem proportional_of_coeffTendsto {σ : Type*} {q : ℕ → MvPolynomial σ ℝ}
    {Q P : MvPolynomial σ ℝ} {c : ℕ → ℝ} (hQ : Q ≠ 0) (hP : P ≠ 0)
    (hq : CoeffTendsto q Q) (hp : CoeffTendsto (fun n => c n • q n) P) :
    ∃ s : ℝ, s ≠ 0 ∧ P = s • Q := by
  obtain ⟨a, ha⟩ : ∃ a, Q.coeff a ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.ext _ _ (by simpa using h))
  let s := P.coeff a / Q.coeff a
  have hs : Tendsto c atTop (𝓝 s) := by
    refine Tendsto.congr' ?_ ((hp a).div (hq a) ha)
    filter_upwards [(hq a).eventually_ne ha] with n hn
    change (c n • q n).coeff a / (q n).coeff a = c n
    rw [coeff_smul, smul_eq_mul, mul_div_cancel_right₀ _ hn]
  have he : P = s • Q :=
    MvPolynomial.ext _ _ fun b => tendsto_nhds_unique (hp b) ((CoeffTendsto.smul hs hq) b)
  exact ⟨s, fun h => hP (by simp [he, h]), he⟩

private theorem prod_smul_polynomial {V σ : Type*} [Fintype V] (r : V → ℝ)
    (p : V → MvPolynomial σ ℝ) : (∏ i, r i • p i) = (∏ i, r i) • ∏ i, p i := by
  simp only [← C_mul', Finset.prod_mul_distrib, ← map_prod]

end
end RotorTranslateLimit

open RotorTranslateLimit in
/-- L6438–L6446. Every nonzero coefficient limit has the prescribed site factors. -/
theorem RotorTranslateLimit.proof : RotorTranslateLimit.Stmt := by
  intro d V instV N hN x c P hP hc
  obtain ⟨φ, t, hφ, ht⟩ := siteParameters_subsequence x
  let a (n : ℕ) (i : V) : Fin (d + 1) → ℝ := fun j => x (φ n) (i, j)
  let r (n : ℕ) (i : V) : ℝ := (siteParameters (a n i)).1 ^ N i
  let q (n : ℕ) (i : V) : RotorPoly V d := r n i • rotorSiteFactor i (N i) (a n i)
  let Q (i : V) : RotorPoly V d := normalizedSite i (N i) (t i).1 (t i).2.1 (t i).2.2
  have hq (i : V) : CoeffTendsto (fun n => q n i) (Q i) :=
    tendsto_site_from_parameters i (N i) (ht i)
  have hfactor (i : V) := normalizedSite_factor i (N i) (hN i) _ _ _
    (limit_siteParameters (ht i)).1 (limit_siteParameters (ht i)).2
  choose s p hs hp hform hQ using hfactor
  have hne : (∏ i, Q i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    change normalizedSite i (N i) (t i).1 (t i).2.1 (t i).2.2 ≠ 0
    exact (hQ i).symm ▸ smul_ne_zero (hs i) (hp i)
  let R (n : ℕ) : ℝ := ∏ i, r n i
  have hR (n : ℕ) : R n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (siteParameters_relations (a n i)).1.ne'
  have hprod (n : ℕ) :
      (∏ i, q n i) = R n • (rotorProduct N : RotorPoly V d).translate (x (φ n)) := by
    rw [translate_rotorProduct]
    exact prod_smul_polynomial (r n) (fun i => rotorSiteFactor i (N i) (a n i))
  have hscaled (n : ℕ) : (c (φ n) / R n) • ∏ i, q n i =
      c (φ n) • (rotorProduct N : RotorPoly V d).translate (x (φ n)) := by
    rw [hprod, smul_smul, div_mul_cancel₀ _ (hR n)]
  have hlimit : CoeffTendsto (fun n => (c (φ n) / R n) • ∏ i, q n i) P := by
    intro b
    simpa only [hscaled, Function.comp_def] using (hc b).comp hφ.tendsto_atTop
  obtain ⟨w, hw, hPprod⟩ := proportional_of_coeffTendsto hne hP
    (.prod Finset.univ fun i _ => hq i) hlimit
  refine ⟨w * ∏ i, s i, p, mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun i _ => hs i), hform, ?_⟩
  have hQ' (i : V) : Q i = s i • p i := hQ i
  simp only [hPprod, hQ', prod_smul_polynomial, smul_smul]

end SigmaModel
