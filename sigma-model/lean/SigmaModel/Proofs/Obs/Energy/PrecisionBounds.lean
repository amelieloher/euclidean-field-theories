module

public import SigmaModel.Statements.Obs.Energy
import SigmaModel.Proofs.Obs.Energy.BlockCoercivity
import SigmaModel.Proofs.Obs.Energy.PrecisionGram
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! `PrecisionBounds`: coercivity, range, and exponential sums (L1237–L1248). -/

public section

namespace SigmaModel

open ObsEnergy

private theorem precision_coercive {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {O : StepOps G G'} {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (hT : T.IsCoarse g T') (hQ : O.avg = foldKernel T'.lift T.proj g.avg)
    {c₀ N : ℝ} (hc₀ : 0 < c₀) (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N)
    (h₀ : ∀ x y, Summable fun e => (√c₀ * gradKer T.step e x) * (√c₀ * gradKer T.step e y))
    (h₁ : ∀ x y, Summable fun e =>
      kerMul O.root (gradKer T.step) e x * kerMul O.root (gradKer T.step) e y)
    (hq : ∀ x y, Summable fun Y => O.avg Y x * O.avg Y y) (S : Finset G) (f : G → ℝ) :
    (min c₀ 1 / (2 * N ^ 2)) * ∑ x ∈ S, f x ^ 2 ≤
      ∑ x ∈ S, ∑ y ∈ S, f x * O.gram T.step c₀ x y * f y := by
  classical
  let F (x : G) := if x ∈ S then f x else 0
  have hFzero (x : G) (hx : x ∉ S) : F x = 0 := ite_eq_right hx
  have hF : Summable fun x => F x ^ 2 :=
    summable_of_ne_finset_zero (fun x hx => by rw [hFzero x hx]; norm_num)
  have hFsum : (∑' x, F x ^ 2) = ∑ x ∈ S, f x ^ 2 := by
    rw [tsum_eq_sum (s := S) (fun x hx => by rw [hFzero x hx]; norm_num)]
    exact Finset.sum_congr rfl fun x hx => by simp [F, hx]
  let D₀ (e : EdgeOf G) (x : G) := √c₀ * gradKer T.step e x
  let D₁ := kerMul O.root (gradKer T.step)
  obtain ⟨hD₀, hg₀⟩ := gram_quadratic D₀ h₀ S f
  obtain ⟨_, hg₁⟩ := gram_quadratic D₁ h₁ S f
  obtain ⟨hA, hgA⟩ := gram_quadratic O.avg hq S f
  have hgrad (e : EdgeOf G) : (∑ x ∈ S, D₀ e x * f x) ^ 2 = c₀ * edgeDiff T F e ^ 2 := by
    have he : (∑ x ∈ S, gradKer T.step e x * f x) = edgeDiff T F e := by
      simp only [edgeDiff, gradKer, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', F]
    simp only [D₀, mul_assoc, ← Finset.mul_sum, he, mul_pow, Real.sq_sqrt hc₀.le]
  simp only [hgrad] at hD₀ hg₀
  have hd : Summable fun e => edgeDiff T F e ^ 2 := by
    apply (hD₀.mul_left c₀⁻¹).congr
    intro e
    rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
  let q (Y : G') := ∑ x ∈ S, O.avg Y x * f x
  have hqa (Y : G') : q Y = ∑ k : g.block, g.weight k *
      F (blockSiteEquiv hg.lawful hT (Y, k)) := by
    have hs : Summable fun x => foldKernel T'.lift T.proj g.avg Y x * F x :=
      summable_of_ne_finset_zero (fun x hx => by rw [hFzero x hx, mul_zero])
    rw [← avg_apply hg.lawful hT Y F hs,
      tsum_eq_sum (s := S) (fun x hx => by rw [hFzero x hx, mul_zero])]
    exact Finset.sum_congr rfl fun x hx => by simp [F, hx, hQ]
  have hp := grid_coercivity hg hT hN hcard F hF hd q hA hqa
  rw [hFsum] at hp
  have hden : 0 < 2 * N ^ 2 := by positivity
  have hmin : 0 ≤ min c₀ 1 := le_min hc₀.le zero_le_one
  rw [gram_split O T.step c₀ h₀ h₁]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hg₀, hg₁, hgA, tsum_mul_left]
  calc
    _ ≤ min c₀ 1 * ((∑' e, edgeDiff T F e ^ 2) + ∑' Y, q Y ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      convert mul_le_mul_of_nonneg_left hp hmin using 1
      ring
    _ ≤ c₀ * (∑' e, edgeDiff T F e ^ 2) + ∑' Y, q Y ^ 2 := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (tsum_nonneg fun _ => sq_nonneg _))
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (min_le_right c₀ 1) (tsum_nonneg fun Y => sq_nonneg (q Y)))
    _ ≤ _ := by
      have hs : 0 ≤ ∑' e, (∑ x ∈ S, D₁ e x * f x) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
      change _ ≤ (c₀ * (∑' e, edgeDiff T F e ^ 2) + _) + ∑' Y, q Y ^ 2
      exact add_le_add (le_add_of_nonneg_right hs) le_rfl

private theorem precision_range {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {g : StepGrid} (O : StepOps Lattice Lattice)
    (hg : g.IsLawful) (hT : T.IsCoarse g T') {c₀ : ℝ} {r : ℕ}
    (havg : O.avg = g.avg) (hr : 4 * g.side + 4 ≤ r)
    (h₀ : ∀ x y, Summable fun e => (√c₀ * gradKer T.step e x) * (√c₀ * gradKer T.step e y))
    (h₁ : ∀ x y, Summable fun e =>
      kerMul ((O.trunc g (r / 10 : ℕ)).fold T T').root (gradKer T.step) e x *
      kerMul ((O.trunc g (r / 10 : ℕ)).fold T T').root (gradKer T.step) e y) :
    ∀ x y, ((O.trunc g (r / 10 : ℕ)).fold T T').gram T.step c₀ x y ≠ 0 →
      T.dist x y ≤ r := by
  let U := (O.trunc g (r / 10 : ℕ)).fold T T'
  have hQ : U.avg = foldKernel T'.lift T.proj g.avg := by
    change foldKernel T'.lift T.proj O.avg = _
    rw [havg]
  have hrat : 10 * (r / 10) ≤ r := by omega
  have hr' : (4 : ℝ) * g.side + 4 ≤ r := by exact_mod_cast hr
  have hrat' : (10 : ℝ) * (r / 10 : ℕ) ≤ r := by exact_mod_cast hrat
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have h1 x y : gramOf (fun e z => √c₀ * gradKer T.step e z) x y ≠ 0 → T.dist x y ≤ r := by
    intro h
    refine (gram_range (T := T) Prod.fst (s := 1) (fun e z hn => ?_) x y h).trans ?_
    · exact grad_range T e z (right_ne_zero_of_mul hn)
    · linarith
  have h2 x y : gramOf (kerMul U.root (gradKer T.step)) x y ≠ 0 → T.dist x y ≤ r := by
    intro h
    refine (gram_range (T := T) Prod.fst (s := (r / 10 : ℕ) + 1) ?_ x y h).trans ?_
    · intro e z hn
      obtain ⟨f, hf, hz⟩ := kerMul_ne_zero hn
      exact (dist_triangle T e.1 f.1 z).trans
        (add_le_add (root_range (g := g) O _ e f hf) (grad_range T f z hz))
    · linarith
  have h3 x y : gramOf U.avg x y ≠ 0 → T.dist x y ≤ r := by
    intro h
    rw [hQ] at h
    refine (gram_range (T := T) (T.blockBase g T') (avg_range hg hT) x y h).trans ?_
    linarith
  intro x y hn
  change U.gram T.step c₀ x y ≠ 0 at hn
  simp only [gram_split U T.step c₀ h₀ h₁] at hn
  by_contra! h
  rw [not_not.mp (fun h' => h.not_ge (h1 x y h')),
    not_not.mp (fun h' => h.not_ge (h2 x y h')),
    not_not.mp (fun h' => h.not_ge (h3 x y h')), add_zero, add_zero] at hn
  exact hn rfl

/-- The full precision has uniform coercivity, finite range and exponential bounds. -/
theorem PrecisionBounds.proof : PrecisionBounds.Stmt := by
  intro A F c₀ c B ℓ hc₀ hc
  let N : ℝ := (blockBox ℓ).card + 1
  let bE := 4 * Real.exp c
  let bQ := N * Real.exp (c * (2 * ℓ))
  let R := max (√c₀ * bE) (max (max B 0 * bE) bQ)
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN' : 0 < N := by linarith
  have hbE : 0 < bE := by dsimp [bE]; positivity
  have hbQ : 0 < bQ := by dsimp [bQ]; positivity
  have hR : 0 < R := hbQ.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c, min c₀ 1 / (2 * N ^ 2), (R * R + R * R) + R * R, 4 * ℓ + 4,
    hc, div_pos (lt_min hc₀ zero_lt_one) (by positivity), by positivity, ?_⟩
  intro O g κ C ε ε' hO hl G G' _ _ T T' hT r hr
  let U := (O.trunc g (r / 10 : ℕ)).fold T T'
  have hg := hO.grid
  have hQ : U.avg = foldKernel T'.lift T.proj g.avg := by
    change foldKernel T'.lift T.proj O.avg = _
    rw [hO.step.2.2.1]
  have hcard : (Fintype.card g.block : ℝ) ≤ N := by
    have h := block_card_le hg.lawful
    rw [hl] at h
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  have hE : KernelLe (fun e : EdgeOf G => T.dist e.1) c (gradKer T.step) bE bE :=
    kernel_mono (grad_bound T hc.le) (by dsimp [bE]; linarith [Real.exp_pos c]) le_rfl
  have hroot := kernel_mono
    (folded_root_bound T T' (g := g) hO.step.2.2.2.1 hc.le hO.bounded.root (r / 10 : ℕ))
    (le_max_left B 0) (le_max_left B 0)
  have h₁ := (weighted_mul T (Prod.fst : EdgeOf G → G) Prod.fst id hc.le
    (le_max_right B 0) (le_max_right B 0) hbE.le hbE.le hroot hE).2
  have hD₁ : KernelLe (fun e : EdgeOf G => T.dist e.1) c
      (kerMul U.root (gradKer T.step)) R R :=
    kernel_mono h₁ ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₀ := kernel_scale (Real.sqrt_nonneg c₀) hE
  have hD₀ : KernelLe (fun e : EdgeOf G => T.dist e.1) c
      (fun e x => √c₀ * gradKer T.step e x) R R :=
    kernel_mono h₀ (le_max_left _ _) (le_max_left _ _)
  have hQa : KernelLe (fun Y x => T.dist (T.blockBase g T' Y) x) c U.avg bQ bQ := by
    rw [hQ]
    simpa only [hl] using avg_bound hg hT hc.le hN hcard
  have hAQ : KernelLe (fun Y x => T.dist (T.blockBase g T' Y) x) c U.avg R R :=
    kernel_mono hQa ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hs₀, hb₀⟩ := weighted_gram T Prod.fst hc.le hR.le hR.le hD₀
  obtain ⟨hs₁, hb₁⟩ := weighted_gram T Prod.fst hc.le hR.le hR.le hD₁
  obtain ⟨hsQ, hbQ⟩ := weighted_gram T (T.blockBase g T') hc.le hR.le hR.le hAQ
  change IsWindowPrecision (U.gram T.step c₀) T.dist _ _ c r
  refine ⟨?_, precision_coercive hg hT hQ hc₀ hN hcard hs₀ hs₁ hsQ, ?_, ?_⟩
  · intro x y
    simp only [gram_split U T.step c₀ hs₀ hs₁]
    rw [gram_symm _ x y, gram_symm _ x y, gram_symm _ x y]
  · exact precision_range O hg.lawful hT hO.step.2.2.1 (by simpa only [hl] using hr) hs₀ hs₁
  · rw [gram_split U T.step c₀ hs₀ hs₁]
    exact kernel_add (kernel_add hb₀ hb₁) hbQ

end SigmaModel
