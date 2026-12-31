module

public import SigmaModel.Statements.Moves.Selection
public import SigmaModel.Proofs.Moves.Caps.SquareIncidence
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# CompactMassSquare (P2:L1606–1616)

Choose a maximizer of the radius-l square mass weighted by the exponential
of minus half the distance from the input centre. Incidence counting gives
the lower bound and the ratio; the upper energy bound confines the maximizer.
-/

public section

namespace SigmaModel.MoveCaps

open Compact Bg.PathGeometry CompactPass ScreenChains CompactMargins

variable {R n : ℕ} [NeZero R]

omit [NeZero R] in
private theorem power_nonneg (q : Config (Site R R) n) (e : Bond R) :
    0 ≤ chord q e ^ p := Real.rpow_nonneg (norm_nonneg _) _

private theorem squarePower_eq (q : Config (Site R R) n) (z : Site R R) (l : ℕ) :
    squarePower q z l = boxMass (fun e => chord q e ^ p) z l := by
  unfold squarePower boxMass
  rfl

private theorem squarePower_nonneg (q : Config (Site R R) n) (z : Site R R) (l : ℕ) :
    0 ≤ squarePower q z l := by
  rw [squarePower_eq]
  exact boxMass_nonneg _ (power_nonneg q) _ _

private theorem squarePower_upper (q : Config (Site R R) n) {ω : ℝ} (hω : 0 ≤ ω)
    (z : Site R R) (l : ℕ) (hl : ω*l ≤ 1) :
    squarePower q z l ≤ Real.exp 2 * Ecut ω q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_le_Ecut q ω z) (by positivity))
  unfold squarePower weightedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  split
  · rename_i he
    have hd : (bondDistance z e : ℝ) ≤ 2*l := by
      exact_mod_cast (min_le_left _ _).trans (dist_of_mem_coordinateBall he.1)
    have hh : 1 ≤ Real.exp 2 * Real.exp (-ω * bondDistance z e) := by
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hd hω]
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (power_nonneg q e)
  · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (power_nonneg q e))

private noncomputable def weightedBox (q : Config (Site R R) n)
    (x : Site R R) (ω : ℝ) (l : ℕ) (z : Site R R) : ℝ :=
  Real.exp (-(ω/2) * siteDist x z) * squarePower q z l

private theorem box_le_max (q : Config (Site R R) n) {ω : ℝ} (hω : 0 < ω)
    {l : ℕ} (hlω : ω*l ≤ 1) {x y : Site R R}
    (hmax : ∀ z, weightedBox q x ω l z ≤ weightedBox q x ω l y)
    (z : Site R R) (hz : z ∈ ball y (5*l)) :
    squarePower q z l ≤ Real.exp 5 * squarePower q y l := by
  have hd : (siteDist y z : ℝ) ≤ 10*l := by
    exact_mod_cast (show siteDist y z ≤ 10*l from
      (dist_of_mem_coordinateBall hz).trans_eq (by ring))
  have ht : (siteDist x z : ℝ) ≤ siteDist x y + siteDist y z := by
    exact_mod_cast dist_triangle x y z
  have he : Real.exp ((ω/2) * siteDist x z) *
      Real.exp (-(ω/2) * siteDist x y) ≤ Real.exp 5 := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left ht hω.le,
      mul_le_mul_of_nonneg_left hd hω.le]
  have h := mul_le_mul_of_nonneg_left (hmax z)
      (Real.exp_nonneg ((ω/2) * siteDist x z))
  unfold weightedBox at h
  rw [← mul_assoc, ← Real.exp_add, show ω/2 * (siteDist x z : ℝ) +
    -(ω/2) * siteDist x z = 0 by ring, Real.exp_zero, one_mul, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (squarePower_nonneg q y l))

private theorem large_box_ratio (q : Config (Site R R) n)
    {ω : ℝ} (hω : 0 < ω) {l : ℕ} (hl : 2 ≤ l) (hlω : ω*l ≤ 1)
    (hR : 10*l+1 ≤ R) {x y : Site R R}
    (hmax : ∀ z, weightedBox q x ω l z ≤ weightedBox q x ω l y) :
    squarePower q y (4*l) ≤ 121 * Real.exp 5 * squarePower q y l := by
  classical
  let B := Finset.univ.filter (fun e : Bond R => e.1 ∈ ball y (4*l) ∧ e.tip ∈ ball y (4*l))
  let S := ball y (5*l)
  have hnear (e : Bond R) (he : e ∈ B) (z : Site R R)
      (hz : z ∈ ball e.1 (l-1)) : z ∈ S ∧ (1:ℝ) ≤ 1 := by
    have hbase := (Finset.mem_filter.mp he).2.1
    rw [mem_ball_iff] at hbase hz
    refine ⟨?_, le_rfl⟩
    rw [mem_ball_iff]
    have ht := maxDist_triangle y e.1 z
    omega
  have hi := boxMass_incidence (fun e => chord q e ^ p) (fun _ => 1) (fun _ => 1)
    (power_nonneg q) (fun _ => zero_le_one) (fun _ => zero_le_one)
    B S (by omega : 1 ≤ l) (by omega : 2*l+1 ≤ R) hnear
  have hB : (∑ e ∈ B, chord q e ^ p) = squarePower q y (4*l) := by
    simp [B, squarePower, Finset.sum_filter]
  simp only [one_mul, hB, ← squarePower_eq] at hi
  have hs : (∑ z ∈ S, squarePower q z l) ≤
      (S.card : ℝ) * (Real.exp 5 * squarePower q y l) := by
    calc
      _ ≤ ∑ _z ∈ S, Real.exp 5 * squarePower q y l :=
        Finset.sum_le_sum fun z hz => box_le_max q hω hlω hmax z hz
      _ = _ := by simp
  have hc : (S.card : ℝ) ≤ 121*(l:ℝ)^2 := by
    dsimp [S]
    rw [coordinateBall_card _ _ (by omega : 2*(5*l)+1 ≤ R)]
    push_cast
    have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (Real.exp_nonneg 5) (squarePower_nonneg q y l))
  have hlpos : 0 < (l:ℝ)^2 := by
    have : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    positivity
  apply (mul_le_mul_iff_of_pos_left hlpos).mp
  calc
    _ ≤ _ := hi.trans (hs.trans hprod)
    _ = _ := by ring

private theorem weightedBox_lower (q : Config (Site R R) n)
    {ω : ℝ} (hω : 0 < ω) {l : ℕ} (hl : 2 ≤ l) (hlω : ω*l ≤ 1)
    (hR : 2*l+1 ≤ R) {x y : Site R R}
    (hmax : ∀ z, weightedBox q x ω l z ≤ weightedBox q x ω l y) :
    (ω*(l:ℝ))^2 * weightedEnergy ω q x ≤
      64 * Real.exp 3 * weightedBox q x ω l y := by
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hω1 : ω ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hl' hω.le]
  have hnear (e : Bond R) (_ : e ∈ Finset.univ) (z : Site R R)
      (hz : z ∈ ball e.1 (l-1)) :
      z ∈ Finset.univ ∧ Real.exp (-ω * bondDistance x e) ≤
        Real.exp 3 * Real.exp (-ω * siteDist x z) := by
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd : (siteDist e.1 z : ℝ) ≤ 2*l := by
      exact_mod_cast (dist_of_mem_coordinateBall hz).trans (by omega : 2*(l-1) ≤ 2*l)
    have ht : (siteDist x z : ℝ) ≤ siteDist x e.1 + siteDist e.1 z := by
      exact_mod_cast dist_triangle x e.1 z
    have hb : (siteDist x e.1 : ℝ) ≤ bondDistance x e + 1 := by
      exact_mod_cast site_dist_tip x e
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hd hω.le,
      mul_le_mul_of_nonneg_left ht hω.le, mul_le_mul_of_nonneg_left hb hω.le]
  have hi := boxMass_incidence (fun e => chord q e ^ p)
    (fun e => Real.exp (-ω * bondDistance x e))
    (fun z => Real.exp 3 * Real.exp (-ω * siteDist x z))
    (power_nonneg q) (fun _ => Real.exp_nonneg _)
    (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    Finset.univ Finset.univ (by omega : 1 ≤ l) hR hnear
  simp only [← squarePower_eq] at hi
  change (l:ℝ)^2 * weightedEnergy ω q x ≤
    ∑ z : Site R R, (Real.exp 3 * Real.exp (-ω * siteDist x z)) * squarePower q z l at hi
  have ht : ∀ z, Real.exp (-ω * siteDist x z) * squarePower q z l ≤
      weightedBox q x ω l y * Real.exp (-(ω/2) * siteDist x z) := by
    intro z
    have hh := mul_le_mul_of_nonneg_right (hmax z)
      (Real.exp_nonneg (-(ω/2) * siteDist x z))
    unfold weightedBox at hh ⊢
    calc
      _ = Real.exp (-(ω/2) * siteDist x z) * squarePower q z l *
            Real.exp (-(ω/2) * siteDist x z) := by
        rw [mul_right_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hh
  have hb := site_exp_sum (R := R) (a := ω/2) (by positivity) x
  rw [expMass_of_le_one (by linarith)] at hb
  have hP : 0 ≤ weightedBox q x ω l y :=
    mul_nonneg (Real.exp_nonneg _) (squarePower_nonneg q y l)
  have hsum : (l:ℝ)^2 * weightedEnergy ω q x ≤
      Real.exp 3 * (weightedBox q x ω l y * (16 * (ω/2)⁻¹ ^ 2)) := calc
    _ ≤ _ := hi
    _ ≤ ∑ z : Site R R, Real.exp 3 *
        (weightedBox q x ω l y * Real.exp (-(ω/2) * siteDist x z)) := by
      apply Finset.sum_le_sum
      intro z _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht z) (Real.exp_nonneg _)
    _ = Real.exp 3 * (weightedBox q x ω l y *
        ∑ z : Site R R, Real.exp (-(ω/2) * siteDist x z)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg ω)
  have hid : ω^2 * (Real.exp 3 * (weightedBox q x ω l y * (16 * (ω/2)⁻¹ ^ 2))) =
      64 * Real.exp 3 * weightedBox q x ω l y := by
    field_simp
    ring
  rw [hid] at hmul
  simpa only [mul_pow, mul_assoc] using hmul

private theorem maximizing_mass_lower (q : Config (Site R R) n) {ω θ T : ℝ}
    (hω : 0 < ω) (hθ : 0 < θ) (hT : 0 < T)
    {l : ℕ} (hl : 2 ≤ l) (hlω : ω*l ≤ 1) (hθl : θ/2 ≤ ω*l)
    (hR : 2*l+1 ≤ R) {x y : Site R R} (hE : 3*T < weightedEnergy ω q x)
    (hmax : ∀ z, weightedBox q x ω l z ≤ weightedBox q x ω l y) :
    (256 * Real.exp 3)⁻¹ * θ^2 * T ≤ weightedBox q x ω l y := by
  have h := weightedBox_lower q hω hl hlω hR hmax
  have hsq : θ^2 ≤ 4*(ω*(l:ℝ))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hθl) (show 0 ≤ ω*l + θ/2 by positivity)]
  have hb : θ^2*T ≤ (256 * Real.exp 3) * weightedBox q x ω l y := calc
    _ ≤ (4*(ω*(l:ℝ))^2)*T := mul_le_mul_of_nonneg_right hsq hT.le
    _ ≤ 4*(ω*(l:ℝ))^2 * weightedEnergy ω q x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4*((ω*(l:ℝ))^2 * weightedEnergy ω q x) := by ring
    _ ≤ 4*(64 * Real.exp 3 * weightedBox q x ω l y) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring
  apply (mul_le_mul_iff_of_pos_left (show 0 < 256 * Real.exp 3 by positivity)).mp
  convert hb using 1
  field_simp

private theorem maximizing_mass_local (q : Config (Site R R) n) {ω θ T b : ℝ}
    (hω : 0 < ω) (hT : 0 < T) (hb : 0 < b)
    {l K : ℕ} (hlω : ω*l ≤ 1) (hθl : θ/2 ≤ ω*l)
    (hK : 6 * Real.exp 2 < b * (θ*K/4))
    {x y : Site R R} (hE : Ecut ω q ≤ 6*T)
    (hlo : b*T ≤ weightedBox q x ω l y) : y ∈ ball x (K*l) := by
  have hu : squarePower q y l ≤ Real.exp 2 * (6*T) :=
    (squarePower_upper q hω.le y l hlω).trans
      (mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _))
  let t : ℝ := (ω/2) * siteDist x y
  have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg t)
  unfold weightedBox at hmul
  have ht : Real.exp t * Real.exp (-(ω/2) * siteDist x y) = 1 := by
    rw [← Real.exp_add, show t + -(ω/2) * (siteDist x y : ℝ) = 0 by dsimp [t]; ring,
      Real.exp_zero]
  rw [← mul_assoc (Real.exp t) (Real.exp (-(ω/2) * siteDist x y)), ht, one_mul] at hmul
  have hh : b * Real.exp t ≤ 6 * Real.exp 2 := by
    apply (mul_le_mul_iff_of_pos_right hT).mp
    calc
      _ = Real.exp t * (b*T) := by ring
      _ ≤ _ := hmul.trans hu
      _ = _ := by ring
  apply ball_of_dist
  by_contra! hdist
  have hd : (K:ℝ)*l < siteDist x y := by exact_mod_cast hdist
  have htlo : θ*K/4 ≤ t := by
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hθl (Nat.cast_nonneg (α := ℝ) K),
      mul_le_mul_of_nonneg_left hd.le hω.le]
  have hte : θ*K/4 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  exact (not_lt_of_ge hh) (hK.trans_le (mul_le_mul_of_nonneg_left hte hb.le))

private theorem scale_bounds {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω)
    (hl : 2 ≤ ⌊θ/ω⌋₊) :
    ω * (⌊θ/ω⌋₊ : ℕ) ≤ θ ∧ θ/2 ≤ ω * (⌊θ/ω⌋₊ : ℕ) := by
  have h₁ := Nat.floor_le (div_nonneg hθ.le hω.le)
  have h₂ := Nat.lt_floor_add_one (θ/ω)
  have h₃ : θ < ((⌊θ/ω⌋₊ : ℕ) + 1 : ℝ) * ω := (div_lt_iff₀ hω).mp h₂
  have h₄ : (2:ℝ) ≤ (⌊θ/ω⌋₊ : ℕ) := by exact_mod_cast hl
  exact ⟨by linarith [(le_div_iff₀ hω).mp h₁],
    by nlinarith [mul_le_mul_of_nonneg_left h₄ hω.le]⟩

end SigmaModel.MoveCaps

namespace SigmaModel

open Compact MoveCaps

theorem CompactMassSquare.proof : CompactMassSquare.Stmt := by
  let a : ℝ := (256 * Real.exp 3)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  let N : ℕ := ⌈121 * Real.exp 5⌉₊ + 1
  have hN : 121 * Real.exp 5 ≤ (N:ℝ) := by
    dsimp [N]
    push_cast
    linarith [Nat.le_ceil (121 * Real.exp 5)]
  refine ⟨a, ha, N, by dsimp [N]; omega, ?_⟩
  intro θ hθ hθ1
  obtain ⟨K, hK⟩ := exists_nat_gt (24 * Real.exp 2 / (a * θ^3))
  have hKpos : 0 < K := by
    have h : 0 < (K:ℝ) := lt_trans (by positivity) hK
    exact_mod_cast h
  have hKd : 6 * Real.exp 2 < (a*θ^2) * (θ*K/4) := by
    have h := (div_lt_iff₀ (by positivity : 0 < a*θ^3)).mp hK
    linarith [show (K:ℝ)*(a*θ^3) = 4*((a*θ^2)*(θ*K/4)) by ring]
  refine ⟨K, hKpos, ?_⟩
  intro ω hω l hl T hT n R _ hn hR q x hE hcut
  have hs := scale_bounds hθ hω (show 2 ≤ ⌊θ/ω⌋₊ from hl)
  change ω*(l:ℝ) ≤ θ ∧ θ/2 ≤ ω*(l:ℝ) at hs
  have hlω := hs.1.trans hθ1
  have hR' : 10*l+1 ≤ R := by
    have := Nat.mul_le_mul_right (l+1) (show 1 ≤ K+1 by omega)
    nlinarith
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ
    (weightedBox q x ω l) ⟨x, Finset.mem_univ _⟩
  have hmax z := hy z (Finset.mem_univ z)
  have hlo : a*θ^2*T ≤ weightedBox q x ω l y :=
    maximizing_mass_lower q hω hθ hT hl hlω hs.2 (by omega) hE hmax
  refine ⟨y, maximizing_mass_local q hω hT (by positivity) hlω hs.2 hKd hcut hlo, ?_, ?_⟩
  · refine hlo.trans ?_
    unfold weightedBox
    have he : Real.exp (-(ω/2) * siteDist x y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (squarePower_nonneg q y l)
  · refine (large_box_ratio q hω hl hlω hR' hmax).trans ?_
    apply mul_le_mul_of_nonneg_right _ (squarePower_nonneg q y l)
    linarith

end SigmaModel
