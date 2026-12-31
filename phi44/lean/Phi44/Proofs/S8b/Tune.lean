module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Shooting
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Step
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The tuned mass and its uniform margin (paper lines 2327–2353). -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology

private theorem tune_scale_pos {g : ℝ} (hg : 0 < g) (m : ℕ) :
    0 < couplingScale g m :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _))

private theorem tune_scale_sum {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) {m n : ℕ} (hm : m ≤ n) :
    ∑ j ∈ Finset.Icc m n, couplingScale g j ^ 2 ≤ 2 * couplingScale g m := by
  have hstep (j : ℕ) :
      couplingScale g j ^ 2 ≤ 2 * (couplingScale g j - couplingScale g (j + 1)) := by
    let a := g⁻¹ + (j : ℝ)
    have ha : 1 ≤ a := (one_le_inv₀ hg).2 hg₁ |>.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have ha₀ : 0 < a := zero_lt_one.trans_le ha
    have ha₁ : 0 < a + 1 := by positivity
    change a⁻¹ ^ 2 ≤ 2 * (a⁻¹ - (g⁻¹ + ((j + 1 : ℕ) : ℝ))⁻¹)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    change a⁻¹ ^ 2 ≤ 2 * (a⁻¹ - (a + 1)⁻¹)
    rw [inv_pow]
    field_simp [ha₀, ha₁]
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha) ha₀.le]
  calc
    _ ≤ ∑ j ∈ Finset.Icc m n, 2 * (couplingScale g j - couplingScale g (j + 1)) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = 2 * (couplingScale g m - couplingScale g (n + 1)) := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = -(∑ j ∈ Finset.Icc m n, (couplingScale g (j + 1) - couplingScale g j)) := by
          simp only [← Finset.sum_neg_distrib, neg_sub]
        _ = _ := by rw [Finset.sum_Icc_sub hm, neg_sub]
    _ ≤ _ := by linarith only [tune_scale_pos hg (n + 1)]

private theorem tune_ratio {x y β B D : ℝ} (hx : 0 < x) (hβ : |β| ≤ B)
    (hD : D * x ≤ 1) (hstep : |y - (x - β * x ^ 2)| ≤ D * x ^ 3) :
    |y / x - 1| ≤ (B + 1) * x := by
  have he : y - x = (y - (x - β * x ^ 2)) + -(β * x ^ 2) := by ring
  have hdiff : |y - x| ≤ ((B + 1) * x) * x := calc
    |y - x| ≤ |y - (x - β * x ^ 2)| + |β| * x ^ 2 := by
      rw [he]
      have hab : |β * x ^ 2| = |β| * x ^ 2 :=
        (abs_mul _ _).trans (congrArg (|β| * ·) (abs_of_nonneg (sq_nonneg x)))
      rw [← hab, ← abs_neg (β * x ^ 2)]
      exact abs_add_le _ _
    _ ≤ D * x ^ 3 + B * x ^ 2 :=
      add_le_add hstep (mul_le_mul_of_nonneg_right hβ (sq_nonneg x))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg x)]
  calc
    |y / x - 1| = |(y - x) / x| := by rw [sub_div, div_self hx.ne']
    _ = |y - x| / x := by rw [abs_div, abs_of_pos hx]
    _ ≤ _ := (div_le_iff₀ hx).2 hdiff

private theorem tune_margin {b R : ℝ} {n : ℕ} {r gm : ℕ → ℝ}
    (hb : 5 ≤ b ^ 2) (hR : 0 ≤ R) (hr : r n = 0)
    (hg : ∀ m ≤ n, 0 ≤ gm m)
    (hstep : ∀ m < n, |r (m + 1) - b ^ 2 * r m| ≤ R * gm m ^ 2)
    (hdouble : ∀ m < n, gm (m + 1) ≤ 2 * gm m) :
    ∀ m ≤ n, |r m| ≤ R * gm m ^ 2 := by
  intro m hm
  refine Nat.decreasingInduction (motive := fun m _ => |r m| ≤ R * gm m ^ 2) ?_ ?_ hm
  · intro j hj ih
    have hd := hdouble j hj
    have hsq : gm (j + 1) ^ 2 ≤ 4 * gm j ^ 2 := by
      calc
        _ ≤ (2 * gm j) ^ 2 := pow_le_pow_left₀ (hg _ hj) hd 2
        _ = _ := by ring
    have ht : b ^ 2 * |r j| ≤ R * gm j ^ 2 + |r (j + 1)| := by
      have he : b ^ 2 * r j = -(r (j + 1) - b ^ 2 * r j) + r (j + 1) := by ring
      calc
        b ^ 2 * |r j| = |b ^ 2 * r j| := by rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
        _ ≤ |r (j + 1) - b ^ 2 * r j| + |r (j + 1)| := by
          conv_lhs => rw [he]
          simpa only [abs_neg] using abs_add_le (-(r (j + 1) - b ^ 2 * r j)) (r (j + 1))
        _ ≤ _ := add_le_add_left (hstep j hj) _
    have hnext := ih.trans (mul_le_mul_of_nonneg_left hsq hR)
    have hfive := mul_le_mul_of_nonneg_right hb (abs_nonneg (r j))
    linarith only [ht, hnext, hfive]
  · rw [hr, abs_zero]
    positivity

private theorem tune_beta_bound {b Q M : ℕ} [NeZero b] [NeZero Q] {θ d D : ℝ}
    (hb : (1 : ℝ) ≤ b) (hd : 0 < d) (hD : 0 ≤ D) (s : Stop b θ M)
    {m : ℕ} (hm : m ≤ s.n) {ν : ℝ}
    (h : |betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m) - 9 * Real.log b / (8 * Real.pi ^ 2)| ≤
      D * (((b : ℝ) ^ m) ^ (-d) + ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ d)) :
    |betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m)| ≤
      |9 * Real.log b / (8 * Real.pi ^ 2)| + 2 * D := by
  have hp : ((b : ℝ) ^ m) ^ (-d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb) (neg_nonpos.mpr hd.le)
  have hq : ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ d ≤ 1 :=
    Real.rpow_le_one (by positivity)
      ((div_le_one (pow_pos (zero_lt_one.trans_le hb) _)).2 (pow_le_pow_right₀ hb hm)) hd.le
  let β := betaCoef b m (levelSide Q b M (m + 1)) ν (s.sched m)
  let β₀ : ℝ := 9 * Real.log b / (8 * Real.pi ^ 2)
  calc
    |β| = |(β - β₀) + β₀| := by rw [sub_add_cancel]
    _ ≤ |β - β₀| + |β₀| := abs_add_le _ _
    _ ≤ D * (((b : ℝ) ^ m) ^ (-d) + ((b : ℝ) ^ m / (b : ℝ) ^ s.n) ^ d) + |β₀| :=
      add_le_add_left h _
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (add_le_add hp hq) hD]

private theorem tune_window_transport {b m N P : ℕ} [NeZero b] [NeZero N] [NeZero P]
    (he : N = P) {H : TorusField N → ℝ} {cst : AdmConstants} {t K K' g a ν r G : ℝ} :
    InWindow b m N cst t K K' g a H ν r G ↔
      InWindow b m P cst t K K' g a (transportEnergy he H) ν r G := by
  subst P
  rfl

/-- Theorem 8.15 and the margin, conditional on shooting and the step estimates. -/
public theorem tunedMass_of (h1 : Phi44.Shooting.Stmt) (h2 : Phi44.OneStep.Stmt)
    (h3 : Phi44.EnergyExpansion.Stmt) (h4 : Phi44.FlowCoefficients.Stmt) : Phi44.TunedMass.Stmt := by
  rcases h2 with ⟨_, hB, hR⟩
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [h1, hB, hR] with ϱ hS hB hR
  filter_upwards [hS, hB, hR] with κ hS hB hR
  filter_upwards [hS, hB, hR] with δ hS hB hR
  filter_upwards [hS, hB, hR] with Λ hS hB hR
  filter_upwards [hS, hB, hR, h3, h4, hpos] with ϱ' hS hB hR hE hF hϱ'
  filter_upwards [hS, hB, hR, hF, eventually_ge_atTop (3 : ℕ)] with b hS hB hR hF hb
  intro ib hbodd
  have hb₃ : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) ≤ b := by linarith only [hb₃]
  have hb₅ : (5 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb₃, sq_nonneg ((b : ℝ) - 3)]
  obtain ⟨E, hE₀, hE⟩ := hE b hb hbodd
  filter_upwards [hS hbodd, hB hbodd, hR hbodd, hF hbodd, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with θ hS hB hR hF hθ
  filter_upwards [hS, hB, hR] with Λ' hS hB hR
  filter_upwards [hS, hB, hR] with ς hS hB hR
  intro Q iQ hQ
  obtain ⟨d, hd, F, hF₀, hF⟩ := hF Q hQ
  let B := |9 * Real.log b / (8 * Real.pi ^ 2)| + 2 * F
  have hB₀ : 0 < B + 1 := by dsimp [B]; positivity
  filter_upwards [hS Q hQ, hR Q hQ, eventually_gt_atTop (0 : ℝ)] with K hS hR hK
  obtain ⟨c, hc, S, hS₀, T, _, hS⟩ := hS
  obtain ⟨R, hR₀, hR⟩ := hR 1 le_rfl
  have hB := hB Q hQ K hK 1 le_rfl
  let W : ℝ := 2 / c ^ 2
  have hW : 0 < W := by dsimp [W]; positivity
  let Hc := 2 * E * convexExpMass ϱ'
  have hHc : 0 < Hc := by
    have := convexExpMass_pos hϱ'
    dsimp [Hc]
    positivity
  -- Choose the exported constant before either the band or the wall.
  let C := S + W + Hc + (B + 1) + R + 2 * S ^ 2 / c
  have hTail : 0 < 2 * S ^ 2 / c := by positivity
  have hCS : S ≤ C := by dsimp [C]; linarith only [hW, hHc, hB₀, hR₀, hTail]
  have hCW : W ≤ C := by dsimp [C]; linarith only [hS₀, hHc, hB₀, hR₀, hTail]
  have hCH : Hc ≤ C := by dsimp [C]; linarith only [hS₀, hW, hB₀, hR₀, hTail]
  have hCB : B + 1 ≤ C := by dsimp [C]; linarith only [hS₀, hW, hHc, hR₀, hTail]
  have hCR : R ≤ C := by dsimp [C]; linarith only [hS₀, hW, hHc, hB₀, hTail]
  have hCT : 2 * S ^ 2 / c ≤ C := by dsimp [C]; linarith only [hS₀, hW, hHc, hB₀, hR₀]
  refine ⟨c, hc, C, hS₀.trans_le hCS, ?_⟩
  have hWlarge : Tendsto (fun k : ℝ => W * k) atTop atTop := tendsto_id.const_mul_atTop hW
  filter_upwards [eventually_ge_atTop (T 0)] with Cbar hCbar
  filter_upwards [hS 0 le_rfl Cbar hCbar, hWlarge.eventually hB, hWlarge.eventually hR,
    eventually_gt_atTop (0 : ℝ)] with K' hS hB hR hK'
  obtain ⟨D, hD, hB⟩ := hB
  have hW' : 0 < W * K' := mul_pos hW hK'
  have hK'' : 2 * K' / c ^ 2 = W * K' := by dsimp [W]; ring
  have hwall : W * K' ≤ C * K' := mul_le_mul_of_nonneg_right hCW hK'.le
  -- The expansion and the coupling error have factors controlled by shrinking g.
  filter_upwards [hS, hB, hR, hpos,
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    Ioc_mem_nhdsGT (show 0 < 1 / (2 * (W * K')) by positivity),
    Ioc_mem_nhdsGT (show 0 < 1 / (2 * D) by positivity),
    Ioc_mem_nhdsGT (show 0 < 1 / (2 * (B + 1)) by positivity),
    Ioc_mem_nhdsGT (show 0 < (K / Hc) ^ 2 / 2 by positivity)] with
    g hS hB hR hg hg₁ hgW hgD hgB hgH
  clear * - ϱ κ δ Λ ϱ' b ib θ Λ' ς Q iQ K K' Cbar g c C S W Hc E B R d F D
    hS hB hR hE hF hϱ' hb₁ hb₅ hc hθ hQ hK hCS hCH hCB hCR hCT hTail hHc hE₀
    hF₀ hd hW' hK' hK'' hwall hS₀ hR₀ hD hB₀ hg hg₁ hgW hgD hgB hgH
  intro M s
  obtain ⟨lo, hi, a, z, _, ha, hz, hI, hu, hS⟩ := hS M s s.n le_rfl
  obtain ⟨ν₀, r₀, gm₀, hco₀⟩ := hu.exists_isFlowCoords
  have hin : Icc lo hi ⊆ Ioo a z := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hz⟩
  obtain ⟨hopen, hmono, himage, hbounds⟩ := hS ν₀ r₀ gm₀ hco₀
  have hstop (l : ℝ) : IsStopMass b Q M θ g s.n s.θ' Cbar K' l ↔
      l ∈ Icc lo hi ∧ r₀ s.n l = 0 := by
    unfold IsStopMass
    rw [hI]
    constructor
    · rintro ⟨hl, ν, gm, h⟩
      rw [← s.sched_n] at h
      have he : (ν₀ s.n l, r₀ s.n l, gm₀ s.n l) = (ν, 0, gm) :=
        (hu s.n le_rfl l (hin hl)).unique (hco₀ s.n le_rfl l (hin hl)) h
      exact ⟨hl, congrArg (fun co : ℝ × ℝ × ℝ => co.2.1) he⟩
    · rintro ⟨hl, hr⟩
      refine ⟨hl, ν₀ s.n l, gm₀ s.n l, ?_⟩
      simpa only [s.sched_n, hr] using hco₀ s.n le_rfl l (hin hl)
  constructor
  · have hzero : (0 : ℝ) ∈ r₀ s.n '' Icc lo hi := by
      rw [himage]
      simp only [zero_mul, neg_zero, zero_sub, mem_Icc]
      have hwall₀ : 0 ≤ K' * couplingScale g s.n ^ 2 := by positivity
      exact ⟨neg_nonpos.mpr hwall₀, hwall₀⟩
    obtain ⟨l, hl, hr⟩ := hzero
    exact ⟨l, (hstop l).2 ⟨hl, hr⟩, fun l' h =>
      hmono.injOn ((hstop l').1 h).1 hl (((hstop l').1 h).2.trans hr.symm)⟩
  intro mass hmass
  obtain ⟨hmi, hrn⟩ := (hstop mass).1 hmass
  have hmo := hin hmi
  let a' := (a + mass) / 2
  let z' := (mass + z) / 2
  have ha' : a' < mass := by dsimp [a']; linarith only [hmo.1]
  have hz' : mass < z' := by dsimp [z']; linarith only [hmo.2]
  have hsub : Ioo a' z' ⊆ Ioo a z := by
    intro l hl
    exact ⟨(show a ≤ a' by dsimp [a']; linarith only [hmo.1]).trans_lt hl.1,
      hl.2.trans_le (show z' ≤ z by dsimp [z']; linarith only [hmo.2])⟩
  have hu' : UniqueFlowCoords b Q M θ g s.sched s.n (Ioo a' z') :=
    fun m hm l hl => hu m hm l (hsub hl)
  refine ⟨a', z', ha', hz', hu', ?_⟩
  intro ν r gm hco
  have heq (m : ℕ) (hm : m ≤ s.n) (l : ℝ) (hl : l ∈ Ioo a' z') :
      (ν m l, r m l, gm m l) = (ν₀ m l, r₀ m l, gm₀ m l) :=
    IsFlowCoords.eq_of_unique b Q M hu' hco (fun j hj l hl => hco₀ j hj l (hsub hl)) hm hl
  have heν (m : ℕ) (hm : m ≤ s.n) (l : ℝ) (hl : l ∈ Ioo a' z') :
      ν m l = ν₀ m l := congrArg (fun co : ℝ × ℝ × ℝ => co.1) (heq m hm l hl)
  have her (m : ℕ) (hm : m ≤ s.n) (l : ℝ) (hl : l ∈ Ioo a' z') :
      r m l = r₀ m l := congrArg (fun co : ℝ × ℝ × ℝ => co.2.1) (heq m hm l hl)
  have heg (m : ℕ) (hm : m ≤ s.n) (l : ℝ) (hl : l ∈ Ioo a' z') :
      gm m l = gm₀ m l := congrArg (fun co : ℝ × ℝ × ℝ => co.2.2) (heq m hm l hl)
  have hmem : mass ∈ Ioo a' z' := ⟨ha', hz'⟩
  -- Local equality of the coordinates also identifies the derivative in zCoord.
  have hez (m : ℕ) (hm : m ≤ s.n) : zCoord b m (ν m) (r m) mass = zCoord b m (ν₀ m) (r₀ m) mass := by
    have he : (fun l => ν m l * r m l) =ᶠ[𝓝 mass] (fun l => ν₀ m l * r₀ m l) :=
      (show ∀ᶠ l in 𝓝 mass, l ∈ Ioo a' z' from Ioo_mem_nhds ha' hz').mono fun l hl =>
        congrArg₂ (· * ·) (heν m hm l hl) (her m hm l hl)
    unfold zCoord
    rw [he.deriv_eq]
  have hwin (m : ℕ) (hm : m ≤ s.n) (l : ℝ) (hl : l ∈ Ioo a z) :
      InWindow b m (levelSide Q b M m) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
        (s.sched m) K (W * K') g 0 (flowEnergy b Q M l g m) (ν₀ m l) (r₀ m l) (gm₀ m l) := by
    simpa only [hK'', zero_mul] using (hopen m hm).2.2.2 l hl
  constructor
  · intro m hm
    obtain ⟨hν, hr, hg', _⟩ := hopen m hm
    refine ⟨hν.congr_mono (heν m hm) hsub, hr.congr_mono (her m hm) hsub,
      hg'.congr_mono (heg m hm) hsub, ?_⟩
    intro l hl
    rw [heν m hm l hl, her m hm l hl, heg m hm l hl]
    obtain ⟨ha₀, hadm, hco, hrem, hg₀, hg₂, hν₀, hr₀⟩ := hwin m hm l (hsub hl)
    have hh := mul_le_mul_of_nonneg_right hwall (sq_nonneg (gm₀ m l))
    exact ⟨ha₀, hadm, hco, RemainderLE.mono b m _ hrem hh, hg₀, hg₂, hν₀, hr₀.trans (add_le_add_left hh _)⟩
  let G := fun m => gm₀ m mass
  let rMass := fun m => r₀ m mass
  have hw m hm := hwin m hm mass hmo
  have hG₀ (m : ℕ) (hm : m ≤ s.n) : 0 < G m := (hw m hm).2.2.2.2.1
  have hGg (m : ℕ) (hm : m ≤ s.n) : G m ≤ 2 * g := (hw m hm).2.2.2.2.2.1
  have hsmall {A : ℝ} (hA : 0 < A) (h : g ≤ 1 / (2 * A)) {m : ℕ} (hm : m ≤ s.n) :
      A * G m ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 2 * A by positivity)).1 h
    nlinarith only [this, mul_le_mul_of_nonneg_left (hGg m hm) hA.le]
  have hstep (m : ℕ) (hm : m < s.n) :
      |rMass (m + 1) - (b : ℝ) ^ 2 * rMass m| ≤ R * G m ^ 2 ∧
      |G (m + 1) / G m - 1| ≤ (B + 1) * G m := by
    have hmM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans s.n_le
    have hstepWin : InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
        (s.sched m) K (W * K') g 0 (stepEnergy b Q M mass g m) (ν₀ m mass) (rMass m) (G m) := by
      rw [stepEnergy_eq b Q M mass g m hmM]
      exact (tune_window_transport (levelSide_succ Q b M m hmM)).1 (hw m hm.le)
    have hnext := hco₀ (m + 1) (Nat.succ_le_of_lt hm) mass hmo
    rw [flowEnergy_succ _ _ _ _ _ _ hmM] at hnext
    have hzero : 0 ≤ 1 * G m := by rw [one_mul]; exact (hG₀ m hm.le).le
    have hmassStep := (hR M s m hm _ _ _ _ 0 le_rfl hzero hstepWin).2 _ _ _ hnext
    have hcouplStep := (hB M s m hm _ _ _ _ 0 le_rfl hzero hstepWin).2.2 _ _ _ hnext
    have hνabs := (hw m hm.le).2.2.2.2.2.2.1
    have hν : ν₀ m mass ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
      obtain ⟨hl, hu⟩ := abs_le.mp hνabs
      exact ⟨by linarith only [hl], by linarith only [hu]⟩
    have hβ := tune_beta_bound (Q := Q) hb₁ hd hF₀.le s hm.le
      ((le_add_of_nonneg_right (abs_nonneg _)).trans ((hF M s m hm).1 _ hν).2.2.2)
    exact ⟨by simpa only [zero_mul, add_zero] using hmassStep.1,
      tune_ratio (hG₀ m hm.le) hβ (hsmall hD hgD.2 hm.le)
        (by simpa only [zero_mul, add_zero] using hcouplStep)⟩
  have hdouble (m : ℕ) (hm : m < s.n) : G (m + 1) ≤ 2 * G m := by
    have h := (hstep m hm).2.trans (hsmall hB₀ hgB.2 hm.le)
    apply (div_le_iff₀ (hG₀ m hm.le)).1
    linarith only [le_trans (le_abs_self (G (m + 1) / G m - 1)) h]
  have hmargin := tune_margin hb₅ hR₀.le hrn (fun m hm => (hG₀ m hm).le)
    (fun m hm => (hstep m hm).1) hdouble
  obtain ⟨hν0, hinit, hbds⟩ := hbounds mass hmi
  simp only [zero_mul, add_zero] at hinit
  have ht0 : s.sched 0 = s.θ' / ((b : ℝ) ^ s.n) ^ 2 := by
    unfold Stop.sched
    rw [show 2 * (((0 : ℕ) : ℤ) - s.n) = -(((s.n * 2 : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_mul, div_eq_mul_inv]
  have hinit' := hinit.trans (mul_le_mul_of_nonneg_right hCS (add_pos hg (s.sched_pos 0)).le)
  refine ⟨(heν 0 (Nat.zero_le _) mass hmem).trans hν0, ?_, ?_, ?_⟩
  · rw [heg 0 (Nat.zero_le _) mass hmem, ← ht0]
    calc
      |gm₀ 0 mass - g| = |gm₀ 0 mass / g - 1| * g := by
        have he : gm₀ 0 mass - g = (gm₀ 0 mass / g - 1) * g := by field_simp
        rw [he, abs_mul, abs_of_pos hg]
      _ ≤ (C * (g + s.sched 0)) * g :=
        mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hinit') hg.le
      _ = _ := by ring
  · rw [hez 0 (Nat.zero_le _), ← ht0]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hinit'
  intro m hm
  obtain ⟨hlow, hupp, hzlow, _, _, _, hdiff, hremD⟩ := hbds m hm
  have hzpos : 0 < zCoord b m (ν₀ m) (r₀ m) mass :=
    (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le hzlow
  have hL : c * couplingScale g m ≤ G m := hlow
  obtain ⟨_, hadm, hco, hrem, _, _, _, hrwall⟩ := hw m hm
  obtain ⟨_, _, ⟨ν', t', hbase⟩, _⟩ := hadm
  have hEven : Even (levelSide Q b M m) := hQ.2.2.1.mul_right _
  have hH x y := (hE θ hθ (W * K') hW'.le _ hEven m (s.sched m)
    _ _ _ _ hco (hG₀ m hm) ((hGg m hm).trans (by linarith only [hg₁.2])) hrem
    (by simpa only [add_zero] using hrwall)).2.2 0 x y
  have hhess (x y : TorusSite (levelSide Q b M m)) :
      |hessian (flowEnergy b Q M mass g m) 0 x y -
        (refCov b m (levelSide Q b M m) (ν₀ m mass) (s.sched m))⁻¹ x y| ≤
          Hc * G m * env ϱ' 1 ![x, y] := by
    have hfactor := hsmall hW' hgW.2 hm
    calc
      _ ≤ E * (1 + W * K' * G m) * G m * envGrowth ϱ' 1 ![x, y] 0 := hH x y
      _ ≤ E * (1 + W * K' * G m) * G m * (convexExpMass ϱ' * env ϱ' 1 ![x, y]) :=
        mul_le_mul_of_nonneg_left (convex_growth_zero_le ϱ' hϱ' ![x, y]) (by positivity)
      _ ≤ _ := by
        have hp := convexExpMass_pos hϱ'
        have hv := convex_env_nonneg ϱ' ![x, y]
        have hprod := mul_le_mul_of_nonneg_right (show 1 + W * K' * G m ≤ 2 by linarith only [hfactor])
          (show 0 ≤ E * G m * (convexExpMass ϱ' * env ϱ' 1 ![x, y]) by positivity)
        dsimp [Hc]
        linear_combination hprod
  have hsqrt : Hc * G m ≤ K * Real.sqrt (G m) := by
    have hx : G m ≤ (K / Hc) ^ 2 := (hGg m hm).trans (by linarith only [hgH.2])
    have h := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq (div_nonneg hK.le hHc.le)] at h
    have hh := (le_div_iff₀ hHc).1 h
    have hs := Real.mul_self_sqrt (hG₀ m hm).le
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (G m)), congrArg (Hc * ·) hs]
  have hsum : ∑ j ∈ Finset.Icc m s.n, G j ^ 2 ≤ C * G m := calc
    _ ≤ ∑ j ∈ Finset.Icc m s.n, S ^ 2 * couplingScale g j ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_Icc.mp hj).2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hG₀ j hj').le (hbds j hj').2.1 2
    _ ≤ S ^ 2 * (2 * couplingScale g m) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tune_scale_sum hg (by linarith only [hg₁.2]) hm) (sq_nonneg _)
    _ = (2 * S ^ 2 / c) * (c * couplingScale g m) := by field_simp
    _ ≤ (2 * S ^ 2 / c) * G m := mul_le_mul_of_nonneg_left hL hTail.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hCT (hG₀ m hm).le
  simp only [heν m hm mass hmem, her m hm mass hmem, heg m hm mass hmem, hez m hm]
  refine ⟨⟨hco.2.1, hco.1.1, fun x y => (hhess x y).trans
      (mul_le_mul_of_nonneg_right hsqrt (convex_env_nonneg _ _)), hbase.2.2.2.1, hbase.2.2.2.2⟩,
    fun x y => (hhess x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCH (hG₀ m hm).le) (convex_env_nonneg _ _)),
    (hmargin m hm).trans (mul_le_mul_of_nonneg_right hCR (sq_nonneg _)), ?_, ?_, ?_, ?_⟩
  · simpa only [couplingScale, div_eq_mul_inv] using hL
  · simpa only [couplingScale, div_eq_mul_inv] using
      hupp.trans (mul_le_mul_of_nonneg_right hCS (tune_scale_pos hg m).le)
  · convert hsum using 1
    exact Finset.sum_congr rfl fun j hj => by rw [heg j (Finset.mem_Icc.mp hj).2 mass hmem]
  · intro hmn
    rw [heg (m + 1) (Nat.succ_le_of_lt hmn) mass hmem]
    refine ⟨((hstep m hmn).2).trans (mul_le_mul_of_nonneg_right hCB (hG₀ m hm).le), hzpos, hdiff, ?_⟩
    rw [hK''] at hremD
    exact DerivRemainderLE.mono b m _ hremD (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hwall (hG₀ m hm).le) hzpos.le)

end Phi44.Proofs
