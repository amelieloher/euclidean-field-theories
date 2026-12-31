module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Statements.Obs.Assembly
import SigmaModel.Proofs.Obs.Energy.BlockCoercivity
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport
import SigmaModel.Proofs.Obs.Fold.FoldBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PrecisionAt (L1237–L1248)

The coercivity argument and weighted Gram estimates adapt the Section 4 proofs in
`SigmaModel/Proofs/Obs/Energy/PrecisionBounds.lean` and
`SigmaModel/Proofs/Obs/Energy/PrecisionKernel.lean` (same repository).
The folded root uses the midpoint truncation of `StepOps.cut`, with one additional
unit of support radius when measured between bond bases. The scale lower bound
follows directly from the formula for `stepM`.
-/

public section

namespace SigmaModel

open ObsEnergy

namespace ExpPrecision

private theorem euclNorm_double (x : Lattice) :
    euclNorm (fun i => 2 * x i) = 2 * euclNorm x := by
  unfold euclNorm
  push_cast
  rw [show (2 * (x 0 : ℝ)) ^ 2 + (2 * (x 1 : ℝ)) ^ 2 =
    4 * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (√(4 : ℝ)) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]

private theorem base_le_place (e f : EdgeOf Lattice) :
    euclNorm (e.1 - f.1) ≤ placeDist (edgePlace e) (edgePlace f) + 1 := by
  have he : (fun i => 2 * (e.1 - f.1) i) =
      (edgePlace e - edgePlace f) + (unitStep f.2 - unitStep e.2) := by
    ext i
    simp only [edgePlace, Pi.add_apply, Pi.sub_apply]
    ring
  have h := euclNorm_add_le (edgePlace e - edgePlace f) (unitStep f.2 - unitStep e.2)
  rw [← he, euclNorm_double] at h
  have hunit := euclNorm_add_le (unitStep f.2) (-unitStep e.2)
  rw [euclNorm_neg, unit_length, unit_length] at hunit
  unfold placeDist
  rw [← sub_eq_add_neg] at hunit
  linarith


variable {G : Type} [AddCommGroup G]

private theorem edge_fibre (T : Periods G) (e f : EdgeOf Lattice) :
    (T.proj e.1, e.2) = (T.proj f.1, f.2) ↔
      ∃ p : T.proj.ker, ((p : Lattice) + e.1, e.2) = f := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine ⟨⟨f.1 - e.1, ?_⟩, Prod.ext (sub_add_cancel _ _) h₂⟩
    change T.proj (f.1 - e.1) = 0
    simp [h₁]
  · rintro ⟨p, hp⟩
    rw [← hp, map_add]
    have h : T.proj (p : Lattice) = 0 := p.property
    simp [h]

/-- Truncation and folding preserve the exponential bounds of the root. -/
private theorem folded_cut_root_bound {G' : Type} [AddCommGroup G']
    (T : Periods G) (T' : Periods G')
    {O : StepOps Lattice Lattice} {g : StepGrid} {ε : EdgeCoef} {c B : ℝ}
    (he : O.root = edgeKer ε) (hc : 0 ≤ c)
    (hB : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root B B)
    (s : ℝ) : KernelLe (fun e f : EdgeOf G => T.dist e.1 f.1) c
      ((O.cut g s).fold T T').root B B := by
  let : AddAction T.proj.ker (EdgeOf Lattice) :=
    { vadd := fun p e => ((p : Lattice) + e.1, e.2)
      zero_vadd := fun e => by change (0 + e.1, e.2) = e; simp
      add_vadd := fun p q e => by
        change (((p : Lattice) + q) + e.1, e.2) = ((p : Lattice) + (q + e.1), e.2)
        rw [add_assoc] }
  let le (e : EdgeOf G) : EdgeOf Lattice := (T.lift e.1, e.2)
  let pe (e : EdgeOf Lattice) : EdgeOf G := (T.proj e.1, e.2)
  have hle (e f : EdgeOf Lattice) : ‖(O.cut g s).root e f‖ ≤ ‖O.root e f‖ := by
    change ‖if placeDist (edgePlace e) (edgePlace f) ≤ s then O.root e f else 0‖ ≤ _
    split_ifs <;> simp
  refine FoldBound.proof T.proj.ker _ _ _ _ le pe pe ((O.cut g s).root)
    (fun e f => euclNorm (e.1 - f.1)) (fun e f => T.dist e.1 f.1) c B B hc
    (fun e => by simp [le, pe, T.proj_lift]) (edge_fibre T) (edge_fibre T)
    (fun e => ⟨le e, by simp [pe, le, T.proj_lift]⟩) ?_ ?_ ?_ ?_
  · intro p e h
    change ((p : Lattice) + e.1, e.2) = e at h
    apply Subtype.ext
    exact add_right_cancel (show (p : Lattice) + e.1 = (0 : Lattice) + e.1 by
      simpa only [zero_add] using congrArg Prod.fst h)
  · intro p e f
    have hd (x y : Lattice) : (p : Lattice) + x - (p + y) = x - y := by abel
    have hp : edgePlace ((p : Lattice) + e.1, e.2) -
        edgePlace ((p : Lattice) + f.1, f.2) = edgePlace e - edgePlace f := by
      ext i
      simp only [edgePlace, Pi.sub_apply, Pi.add_apply]
      ring
    change (if placeDist (edgePlace ((p : Lattice) + e.1, e.2))
        (edgePlace ((p : Lattice) + f.1, f.2)) ≤ s then
      O.root ((p : Lattice) + e.1, e.2) ((p : Lattice) + f.1, f.2) else 0) =
      (if placeDist (edgePlace e) (edgePlace f) ≤ s then O.root e f else 0)
    simp only [placeDist, hp, he, edgeKer, hd]
  · intro e f
    rw [← euclNorm_neg (e.1 - f.1), neg_sub]
    exact dist_le T (by simp [pe, map_sub])
  · constructor
    · intro e
      have h := hB.1 e
      have hl (f : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩
    · intro f
      have h := hB.2 f
      have hl (e : EdgeOf Lattice) := mul_le_mul_of_nonneg_left (hle e f)
        (Real.exp_pos (c * euclNorm (e.1 - f.1))).le
      have hs := h.1.of_nonneg_of_le (fun _ => by positivity) hl
      exact ⟨hs, (hs.tsum_le_tsum hl h.1).trans h.2⟩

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

private theorem cut_root_range {G' : Type} [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {g : StepGrid}
    (O : StepOps Lattice Lattice) (s : ℝ) (e f : EdgeOf G)
    (h : ((O.cut g s).fold T T').root e f ≠ 0) : T.dist e.1 f.1 ≤ s + 1 := by
  obtain ⟨z, hz, hn⟩ := foldKernel_ne_zero h
  have hr : placeDist (edgePlace (T.lift e.1, e.2)) (edgePlace z) ≤ s := by
    by_contra! hle
    exact hn (ite_eq_right hle.not_ge)
  have hb := base_le_place (T.lift e.1, e.2) z
  have hp : T.proj (z.1 - T.lift e.1) = f.1 - e.1 := by
    rw [map_sub, T.proj_lift]
    exact congrArg (fun x : G => x - e.1) (congrArg Prod.fst hz)
  rw [← euclNorm_neg, neg_sub] at hb
  exact (dist_le T hp).trans (hb.trans (add_le_add_left hr 1))


private theorem precision_range {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {g : StepGrid} (O : StepOps Lattice Lattice)
    (hg : g.IsLawful) (hT : T.IsCoarse g T') {c₀ : ℝ} {r : ℕ}
    (havg : O.avg = g.avg) (hr : 4 * g.side + 10 ≤ r)
    (h₀ : ∀ x y, Summable fun e => (√c₀ * gradKer T.step e x) * (√c₀ * gradKer T.step e y))
    (h₁ : ∀ x y, Summable fun e =>
      kerMul ((O.cut g (r / 10 : ℕ)).fold T T').root (gradKer T.step) e x *
      kerMul ((O.cut g (r / 10 : ℕ)).fold T T').root (gradKer T.step) e y) :
    ∀ x y, ((O.cut g (r / 10 : ℕ)).fold T T').gram T.step c₀ x y ≠ 0 →
      T.dist x y ≤ r := by
  let U := (O.cut g (r / 10 : ℕ)).fold T T'
  have hQ : U.avg = foldKernel T'.lift T.proj g.avg := by
    change foldKernel T'.lift T.proj O.avg = _
    rw [havg]
  have hrat : 10 * (r / 10) ≤ r := by omega
  have hr' : (4 : ℝ) * g.side + 10 ≤ r := by exact_mod_cast hr
  have hrat' : (10 : ℝ) * (r / 10 : ℕ) ≤ r := by exact_mod_cast hrat
  have hs : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  have h1 x y : gramOf (fun e z => √c₀ * gradKer T.step e z) x y ≠ 0 → T.dist x y ≤ r := by
    intro h
    refine (gram_range (T := T) Prod.fst (s := 1) (fun e z hn => ?_) x y h).trans ?_
    · exact grad_range T e z (right_ne_zero_of_mul hn)
    · linarith
  have h2 x y : gramOf (kerMul U.root (gradKer T.step)) x y ≠ 0 → T.dist x y ≤ r := by
    intro h
    refine (gram_range (T := T) Prod.fst (s := (r / 10 : ℕ) + 2) ?_ x y h).trans ?_
    · intro e z hn
      obtain ⟨f, hf, hz⟩ := kerMul_ne_zero hn
      exact (dist_triangle T e.1 f.1 z).trans
        (by linarith [cut_root_range (g := g) (T' := T') O _ e f hf,
          grad_range T f z hz])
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

private theorem precision_fixed (A : ℕ → ℝ) (F : FormClass) (c₀ c B : ℝ)
    (ℓ : ℕ) (N : ℝ) (hc₀ : 0 < c₀) (hc : 0 < c) (hN : 1 ≤ N) :
    ∃ a cs Cs : ℝ, 0 < a ∧ 0 < cs ∧ 0 < Cs ∧
      ∀ (O : StepOps Lattice Lattice) (g : StepGrid) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
        O.IsRegularStep g A F c₀ c B κ C ε ε' →
        g.side ≤ ℓ → (Fintype.card g.block : ℝ) ≤ N →
        ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G']
          (T : Periods G) (T' : Periods G'), T.IsCoarse g T' →
          ∀ r : ℕ, 4 * ℓ + 10 ≤ r →
            IsWindowPrecision (((O.cut g (r / 10 : ℕ)).fold T T').gram T.step c₀)
              T.dist cs Cs a r := by
  let bE := 4 * Real.exp c
  let bQ := N * Real.exp (c * (2 * ℓ))
  let R := max (√c₀ * bE) (max (max B 0 * bE) bQ)
  have hN' : 0 < N := by linarith
  have hbE : 0 < bE := by dsimp [bE]; positivity
  have hbQ : 0 < bQ := by dsimp [bQ]; positivity
  have hR : 0 < R := hbQ.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c, min c₀ 1 / (2 * N ^ 2), (R * R + R * R) + R * R, hc,
    div_pos (lt_min hc₀ zero_lt_one) (by positivity), by positivity, ?_⟩
  intro O g κ C ε ε' hO hl hcard G G' _ _ T T' hT r hr
  let U := (O.cut g (r / 10 : ℕ)).fold T T'
  have hg := hO.grid
  have hQ : U.avg = foldKernel T'.lift T.proj g.avg := by
    change foldKernel T'.lift T.proj O.avg = _
    rw [hO.step.2.2.1]
  have hE : KernelLe (fun e : EdgeOf G => T.dist e.1) c (gradKer T.step) bE bE :=
    kernel_mono (grad_bound T hc.le) (by dsimp [bE]; linarith [Real.exp_pos c]) le_rfl
  have hroot := kernel_mono
    (folded_cut_root_bound T T' (g := g) hO.step.2.2.2.1 hc.le hO.bounded.root (r / 10 : ℕ))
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
    have h : (g.side : ℝ) ≤ ℓ := by exact_mod_cast hl
    have hb : N * Real.exp (c * (2 * (g.side : ℝ))) ≤ bQ := by
      dsimp [bQ]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc.le)) hN'.le
    exact kernel_mono (avg_bound hg hT hc.le hN hcard) hb hb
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
  · exact precision_range O hg.lawful hT hO.step.2.2.1 (by omega) hs₀ hs₁
  · rw [gram_split U T.step c₀ hs₀ hs₁]
    exact kernel_add (kernel_add hb₀ hb₁) hbQ

private theorem step_range_large {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (r : ℕ) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, r ≤ stepM n L H k / 10 ^ 5 := by
  let M₀ : ℝ := (r * 10 ^ 5 : ℕ)
  refine ⟨Real.exp (max 1 M₀), fun H hH k => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hstep : H ≤ stepH n L H k := le_add_of_nonneg_right (by positivity)
  have hlog : max 1 M₀ ≤ Real.log (stepH n L H k) := by
    rw [← Real.log_exp (max 1 M₀)]
    exact Real.log_le_log (Real.exp_pos _) (hH.trans hstep)
  have hlog₁ := (le_max_left (1 : ℝ) M₀).trans hlog
  have hM : M₀ ≤ (stepM n L H k : ℝ) :=
    ((le_max_right (1 : ℝ) M₀).trans hlog).trans
      ((le_self_pow₀ hlog₁ (by decide : 2 ≠ 0)).trans (Nat.le_ceil _))
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 5)).mpr
  dsimp [M₀] at hM
  exact_mod_cast hM


private theorem precision_weaken {G : Type} [AddCommGroup G] (T : Periods G)
    {A : G → G → ℝ} {a cs Cs K r : ℝ}
    (ha : 0 < a) (hcs : 0 < cs) (haK : a⁻¹ ≤ K) (hcsK : cs⁻¹ ≤ K) (hCsK : Cs ≤ K)
    (h : IsWindowPrecision A T.dist cs Cs a r) :
    IsWindowPrecision A T.dist K⁻¹ K K⁻¹ r := by
  have h₀ : K⁻¹ ≤ cs := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hcs) hcsK
  have h₁ : K⁻¹ ≤ a := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) haK
  refine ⟨h.symm, fun S f => ?_, h.range, ?_⟩
  · exact (mul_le_mul_of_nonneg_right h₀ (Finset.sum_nonneg fun x _ => sq_nonneg _)).trans
      (h.coercive S f)
  · exact kernelLe_mono (dist_nonneg T) h₁ hCsK hCsK h.bound

end ExpPrecision

open ExpPrecision in
/-- Uniform coercivity, finite range and weighted bounds for the midpoint-cut precision. -/
theorem PrecisionAt.proof : PrecisionAt.Stmt := by
  intro n Cl hn hCl
  have hc₀ : 0 < Cl.c₀ := by linarith [hCl.d_pos, hCl.d_lt]
  refine ⟨0, 1, 0, fun L hL σ a => ?_⟩
  let N : ℝ := (max (blockBox L).card (blockBox (5 * L)).card : ℕ) + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨α, cs, Cs, hα, hcs, _, hp⟩ :=
    precision_fixed Cl.A Cl.F Cl.c₀ Cl.c Cl.B (5 * L) N hc₀ hCl.c_pos hN
  let K := max 1 (max Cs (max cs⁻¹ α⁻¹))
  have hK : 1 ≤ K := le_max_left _ _
  have hCsK : Cs ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hcsK : cs⁻¹ ≤ K := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hαK : α⁻¹ ≤ K := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨H₀, hH₀⟩ := step_range_large hn hL (4 * (5 * L) + 10)
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ⟨K, hK, fun P _ =>
    ⟨H₀, fun H hH k _ X hX => ?_⟩⟩⟩⟩
  intro G G' _ _ T T' hT
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  have hside : X.g.side ≤ 5 * L := by rcases hX.side with h | h <;> omega
  have hcard : (Fintype.card X.g.block : ℝ) ≤ N := by
    have h := block_card_le hO.grid.lawful
    have h' : Fintype.card X.g.block ≤ max (blockBox L).card (blockBox (5 * L)).card := by
      rcases hX.side with hl | hl
      · rw [hl] at h
        exact h.trans (le_max_left _ _)
      · rw [hl] at h
        exact h.trans (le_max_right _ _)
    exact (Nat.cast_le.mpr h').trans (le_add_of_nonneg_right zero_le_one)
  have hr : 4 * (5 * L) + 10 ≤ X.range := by
    simpa only [StepData.range, hX.scaleM.1] using hH₀ H hH k
  have hprec := hp X.O X.g κ C (ε X.lvl) (ε (X.lvl + 1)) hO hside hcard G G' T T' hT
    X.range hr
  rw [hS]
  exact precision_weaken T hα hcs hαK hcsK hCsK hprec

end SigmaModel

