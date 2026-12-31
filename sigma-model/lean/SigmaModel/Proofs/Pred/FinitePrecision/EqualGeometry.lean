module
public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-! Identification of equal cut-grid coordinates and averages (CutEqualGrid),
P2:L2998–3006, L3240–3247, L3477–3481. The index proof is from the project's
earlier development. -/

public section
namespace SigmaModel.PredFinite
open Compact SigmaModel.Pred ObsFold
open scoped Matrix

private theorem regular_side {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) :
    g.fine = g.L * g.coarse := by
  have := hg.2.2.1
  unfold Grid.remainder at hr
  omega

theorem liftIndex_eq (φ : ℝ → ℝ) (g : Grid) (hg : g.Legal) (hr : g.remainder = 0) (x : Lattice) :
    g.liftIndex x = (ordinaryGrid φ g.L).index x := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hL' : (0 : ℤ) < g.L := by exact_mod_cast hL
  have hf : (g.fine : ℤ) = g.L * g.coarse := by
    have := hg.2.2.1; have h := hr; unfold Grid.remainder at h
    have : g.fine = g.L * g.coarse := by omega
    exact_mod_cast this
  have hc : (0 : ℤ) < g.coarse := by have := hg.1; omega
  funext μ
  have h1 : (ordinaryGrid φ g.L).index x μ = x μ / g.L := by
    have hs : (ordinaryGrid φ g.L).slope x μ + ((ordinaryGrid φ g.L).side : ℤ) ^ 2 =
        g.L * (2 * x μ + 1) := by
      obtain ⟨a0, a1⟩ := StepGrid.slope_apply (ordinaryGrid φ g.L) x
      fin_cases μ
      · refine (congrArg (· + _) a0).trans ?_; simp [ordinaryGrid]; ring
      · refine (congrArg (· + _) a1).trans ?_; simp [ordinaryGrid]; ring
    have h2 : (2 * (((ordinaryGrid φ g.L).side : ℕ) : ℤ) ^ 2) = g.L * (2 * g.L) := by
      simp [ordinaryGrid]; ring
    simp only [StepGrid.index]
    rw [hs, h2, Int.mul_ediv_mul_of_pos _ _ hL',
      ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    congr 1; omega
  rw [h1]
  change g.liftAxis (x μ) = _
  have hn : 0 ≤ x μ % (g.fine : ℤ) := Int.emod_nonneg _ (by rw [hf]; positivity)
  simp only [Grid.liftAxis, axisIndex, hr, Nat.mul_zero, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  push_cast
  rw [Int.toNat_of_nonneg hn]
  have key := Int.emod_add_mul_ediv (x μ) (g.fine : ℤ)
  conv_rhs => rw [← key]
  rw [show x μ % (g.fine : ℤ) + g.fine * (x μ / g.fine) =
    x μ % (g.fine : ℤ) + g.L * (g.coarse * (x μ / g.fine)) by rw [hf]; ring,
    Int.add_mul_ediv_left _ _ hL'.ne']
  ring

private theorem ordinary_index (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (x : Lattice) (μ : Fin 2) :
    (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs : (ordinaryGrid φ L).slope x μ + (L : ℤ)^2 =
      L * (2*x μ+1) := by
    obtain ⟨a,b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ)^2 = _
      rw [a]; simp [ordinaryGrid]; ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ)^2 = _
      rw [b]; simp [ordinaryGrid]; ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ)^2) / (2*(L : ℤ)^2) = _
  rw [hs, show 2*(L : ℤ)^2 = L*(2*L) by ring, Int.mul_ediv_mul_of_pos _ _ hL',
    ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem digit_bounds (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (k : Lattice) :
    k ∈ (ordinaryGrid φ L).block ↔ ∀ j, 0 ≤ k j ∧ k j < (L : ℤ) := by
  rw [mem_block (ordinaryGrid_isLawful φ hL)]
  constructor
  · intro h j
    have hz : k j / (L : ℤ) = 0 := (ordinary_index φ hL k j).symm.trans (congrFun h j)
    have hLp : (0 : ℤ) < L := by exact_mod_cast hL
    have he := Int.emod_nonneg (k j) hLp.ne'
    have ht := Int.emod_lt_of_pos (k j) hLp
    simpa only [Int.emod_def, hz, mul_zero, sub_zero] using And.intro he ht
  · intro h
    funext j
    rw [ordinary_index φ hL, Int.ediv_eq_zero_of_lt (h j).1 (h j).2]
    rfl

private theorem coordinate (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (k : Lattice) (j : Fin 2) :
    (ordinaryGrid φ L).coord k j = ((k j : ℝ) - ((L : ℝ)-1)/2)/L := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  obtain ⟨a,b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) k
  fin_cases j
  · change ((ordinaryGrid φ L).slope k 0 : ℝ) / _ = _
    rw [a]
    simp [ordinaryGrid]
    field_simp
  · change ((ordinaryGrid φ L).slope k 1 : ℝ) / _ = _
    rw [b]
    simp [ordinaryGrid]
    field_simp

private theorem axis_val {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (Y k : ℤ) (hk : 0 ≤ k) (hk' : k < g.L) :
    (((((g.L : ℤ) * Y + k : ℤ) : ZMod g.fine).val : ℕ) : ℤ) =
      (g.L : ℤ) * ((Y : ZMod g.coarse).val : ℤ) + k := by
  have hf := regular_side hg hr
  have hY := ZMod.val_lt (Y : ZMod g.coarse)
  have hY' : (0 : ℤ) ≤ ((Y : ZMod g.coarse).val : ℤ) := by positivity
  have he : (g.L : ℤ) * Y + k =
      (g.L : ℤ) * ((Y : ZMod g.coarse).val : ℤ) + k +
        (g.fine : ℤ) * (Y / (g.coarse : ℤ)) := by
    rw [ZMod.val_intCast, hf, Nat.cast_mul]
    have h := Int.emod_add_mul_ediv Y (g.coarse : ℤ)
    nlinarith
  have hlt : (g.L : ℤ) * ((Y : ZMod g.coarse).val : ℤ) + k < g.fine := by
    rw [hf, Nat.cast_mul]
    have hb : ((Y : ZMod g.coarse).val : ℤ) + 1 ≤ g.coarse := by exact_mod_cast hY
    nlinarith
  rw [ZMod.val_intCast, he, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) hlt]


private theorem digit_site_val {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y k : Lattice) (hk : k ∈ (ordinaryGrid φ g.L).block) :
    let x := (Periods.square g.fine g.fine).proj ((ordinaryGrid φ g.L).mat *ᵥ Y + k)
    let y := (Periods.square g.coarse g.coarse).proj Y
    (x.1.val : ℤ) = g.L * (y.1.val : ℤ) + k 0 ∧
      (x.2.val : ℤ) = g.L * (y.2.val : ℤ) + k 1 := by
  have hp : 0 < g.L := by have := hg.2.1; omega
  have hb := (digit_bounds φ hp k).mp hk
  constructor
  · change (((((ordinaryGrid φ g.L).mat *ᵥ Y + k) 0 : ℤ) : ZMod g.fine).val : ℤ)
        = _
    rw [Pi.add_apply, ordinary_mulVec]
    exact axis_val hg hr _ _ (hb 0).1 (hb 0).2
  · change (((((ordinaryGrid φ g.L).mat *ᵥ Y + k) 1 : ℤ) : ZMod g.fine).val : ℤ)
        = _
    rw [Pi.add_apply, ordinary_mulVec]
    exact axis_val hg hr _ _ (hb 1).1 (hb 1).2

private theorem regular_index_val {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) :
    ((x.val / g.L : ℕ) : ZMod g.coarse).val = x.val / g.L := by
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul (by have := hg.2.1; omega), mul_comm,
    ← regular_side hg hr]
  exact ZMod.val_lt x

private theorem digit_site_index {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y k : Lattice) (hk : k ∈ (ordinaryGrid φ g.L).block) :
    g.index ((Periods.square g.fine g.fine).proj
      ((ordinaryGrid φ g.L).mat *ᵥ Y + k)) = (Periods.square g.coarse g.coarse).proj Y := by
  have hp : 0 < g.L := by have := hg.2.1; omega
  have hb := (digit_bounds φ hp k).mp hk
  obtain ⟨h₀,h₁⟩ := digit_site_val hg hr φ Y k hk
  let x := (Periods.square g.fine g.fine).proj ((ordinaryGrid φ g.L).mat *ᵥ Y + k)
  let y := (Periods.square g.coarse g.coarse).proj Y
  have h (a : ZMod g.fine) (b : ZMod g.coarse) (t : ℤ)
      (ht : 0 ≤ t) (ht' : t < g.L)
      (he : (a.val : ℤ) = g.L * (b.val : ℤ) + t) :
      (a.val / g.L : ZMod g.coarse) = b := by
    have hn : a.val = g.L * b.val + t.toNat := by
      exact_mod_cast (by push_cast; rw [Int.toNat_of_nonneg ht]; exact he :
        (a.val : ℤ) = ↑(g.L * b.val + t.toNat))
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : t.toNat < g.L), add_zero,
      ZMod.natCast_zmod_val]
  change g.index x = y
  simp only [Grid.index, axisIndex, hr, Nat.mul_zero, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  exact Prod.ext (h x.1 y.1 (k 0) (hb 0).1 (hb 0).2 h₀)
    (h x.2 y.2 (k 1) (hb 1).1 (hb 1).2 h₁)

private theorem digit_site_raw {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y k : Lattice) (hk : k ∈ (ordinaryGrid φ g.L).block) :
    g.raw φ ((Periods.square g.coarse g.coarse).proj Y)
      ((Periods.square g.fine g.fine).proj ((ordinaryGrid φ g.L).mat *ᵥ Y + k)) =
      (ordinaryGrid φ g.L).rawWeight k := by
  have hp : 0 < g.L := by have := hg.2.1; omega
  have hi := (mem_block (ordinaryGrid_isLawful φ hp) k).mp hk
  obtain ⟨h₀,h₁⟩ := digit_site_val hg hr φ Y k hk
  rw [Grid.raw, ite_eq_left (digit_site_index hg hr φ Y k hk), StepGrid.rawWeight,
    ite_eq_left hi, coordinate φ hp, coordinate φ hp]
  simp only [Grid.coord, Grid.width, axisStart, hr, Nat.min_zero, Nat.add_zero,
    Nat.not_lt_zero, ite_false, show (ordinaryGrid φ g.L).bump = φ from rfl]
  have he₀ := congrArg (fun z : ℤ => (z : ℝ)) h₀
  have he₁ := congrArg (fun z : ℤ => (z : ℝ)) h₁
  push_cast at he₀ he₁ ⊢
  rw [he₀, he₁]
  ring_nf


private theorem digit_site_bij {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y : Lattice) :
    let T := Periods.square g.fine g.fine
    let U := Periods.square g.coarse g.coarse
    let s := ordinaryGrid φ g.L
    Set.BijOn (fun k => T.proj (s.mat *ᵥ Y + k)) (↑s.block)
      (↑(g.block (U.proj Y))) := by
  classical
  have hp : 0 < g.L := by have := hg.2.1; omega
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  let s := ordinaryGrid φ g.L
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_coe, Grid.block, Finset.mem_filter, Finset.mem_univ, true_and]
    exact digit_site_index hg hr φ Y k hk
  · intro a ha b hb hab
    obtain ⟨ha₀,ha₁⟩ := digit_site_val hg hr φ Y a ha
    obtain ⟨hb₀,hb₁⟩ := digit_site_val hg hr φ Y b hb
    change T.proj (s.mat *ᵥ Y + a) = T.proj (s.mat *ᵥ Y + b) at hab
    change ((T.proj (s.mat *ᵥ Y + a)).1.val : ℤ) = _ at ha₀
    change ((T.proj (s.mat *ᵥ Y + a)).2.val : ℤ) = _ at ha₁
    change ((T.proj (s.mat *ᵥ Y + b)).1.val : ℤ) = _ at hb₀
    change ((T.proj (s.mat *ᵥ Y + b)).2.val : ℤ) = _ at hb₁
    rw [hab] at ha₀ ha₁
    funext j
    fin_cases j
    · change a 0 = b 0
      omega
    · change a 1 = b 1
      omega
  · intro x hx
    have hi : g.index x = U.proj Y := (Finset.mem_filter.mp hx).2
    have hval (a : ZMod g.fine) (b : ZMod g.coarse)
        (h : (a.val / g.L : ZMod g.coarse) = b) :
        (a.val : ℤ) = g.L * (b.val : ℤ) + (a.val % g.L : ℕ) := by
      have he := congrArg ZMod.val h
      rw [regular_index_val hg hr] at he
      exact_mod_cast (by rw [← he, add_comm, Nat.mod_add_div] :
        a.val = g.L * b.val + a.val % g.L)
    have h₀ := hval x.1 (U.proj Y).1 (by
      simpa [Grid.index, axisIndex, hr] using congrArg Prod.fst hi)
    have h₁ := hval x.2 (U.proj Y).2 (by
      simpa [Grid.index, axisIndex, hr] using congrArg Prod.snd hi)
    let k : Lattice := ![(x.1.val % g.L : ℕ), (x.2.val % g.L : ℕ)]
    have hk : k ∈ s.block := (digit_bounds φ hp k).mpr (by
      intro j
      fin_cases j
      · change 0 ≤ (↑(x.1.val % g.L) : ℤ) ∧ (↑(x.1.val % g.L) : ℤ) < g.L
        exact ⟨by positivity, by exact_mod_cast Nat.mod_lt x.1.val hp⟩
      · change 0 ≤ (↑(x.2.val % g.L) : ℤ) ∧ (↑(x.2.val % g.L) : ℤ) < g.L
        exact ⟨by positivity, by exact_mod_cast Nat.mod_lt x.2.val hp⟩)
    refine ⟨k, hk, ?_⟩
    obtain ⟨ha,hb⟩ := digit_site_val hg hr φ Y k hk
    apply Prod.ext
    · apply ZMod.val_injective
      change (T.proj (s.mat *ᵥ Y + k)).1.val = x.1.val
      change ((T.proj (s.mat *ᵥ Y + k)).1.val : ℤ) =
        g.L * ((U.proj Y).1.val : ℤ) + (x.1.val % g.L : ℕ) at ha
      exact_mod_cast ha.trans h₀.symm
    · apply ZMod.val_injective
      change (T.proj (s.mat *ᵥ Y + k)).2.val = x.2.val
      change ((T.proj (s.mat *ᵥ Y + k)).2.val : ℤ) =
        g.L * ((U.proj Y).2.val : ℤ) + (x.2.val % g.L : ℕ) at hb
      exact_mod_cast hb.trans h₁.symm

private theorem raw_sum {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y : Lattice) :
    (∑ x : g.X, g.raw φ ((Periods.square g.coarse g.coarse).proj Y) x) =
      ∑ k ∈ (ordinaryGrid φ g.L).block, (ordinaryGrid φ g.L).rawWeight k := by
  classical
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  let s := ordinaryGrid φ g.L
  let y := U.proj Y
  have hbij := digit_site_bij hg hr φ Y
  calc
    _ = ∑ x ∈ g.block y, g.raw φ y x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hn : g.index x ≠ y := by simpa [Grid.block] using hx
      simp [Grid.raw, hn]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun k _ => T.proj (s.mat *ᵥ Y + k))
      · exact fun k hk => hbij.1 hk
      · exact fun a ha b hb h => hbij.2.1 ha hb h
      · intro x hx
        obtain ⟨k,hk,he⟩ := hbij.2.2 hx
        exact ⟨k,hk,he⟩
      · intro k hk
        exact (digit_site_raw hg hr φ Y k hk).symm

theorem equal_liftQ {g : Grid} (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (Y x : Lattice) :
    g.liftQ φ Y x = (ordinaryGrid φ g.L).avg Y x := by
  have hp : 0 < g.L := by have := hg.2.1; omega
  let s := ordinaryGrid φ g.L
  let k := x - s.mat *ᵥ Y
  have hi := liftIndex_eq φ g hg hr x
  by_cases h : g.liftIndex x = Y
  · have hk : k ∈ s.block := by
      apply (mem_block (ordinaryGrid_isLawful φ hp) k).mpr
      have hh := (ordinaryGrid_isLawful φ hp).index_add k Y
      rw [sub_add_cancel] at hh
      have he : s.index x = Y := hi.symm.trans h
      change s.index x = s.index k + Y at hh
      rw [he] at hh
      exact (add_right_cancel ((zero_add Y).trans hh)).symm
    have hx : s.mat *ᵥ Y + k = x := by dsimp [k]; abel
    unfold Grid.liftQ
    rw [ite_eq_left h]
    change g.Q φ ((Periods.square g.coarse g.coarse).proj Y)
      ((Periods.square g.fine g.fine).proj x) = s.weight k
    rw [Grid.Q, ← hx, digit_site_raw hg hr φ Y k hk, raw_sum hg hr φ Y, StepGrid.weight]
  · rw [Grid.liftQ, ite_eq_right h, avg_eq_zero_of_index_ne (ordinaryGrid_isLawful φ hp)]
    exact fun hh => h (hi.trans hh)

theorem equal_Q {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) (φ : ℝ → ℝ) :
    g.Q φ = driftAverageMatrix (ordinaryGrid φ g.L) (Periods.square g.fine g.fine)
      (Periods.square g.coarse g.coarse) := by
  classical
  have hp : 0 < g.L := by have := hg.2.1; omega
  let s := ordinaryGrid φ g.L
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  funext y x
  let Y := U.lift y
  have hY : U.proj Y = y := U.proj_lift _
  have hbij := digit_site_bij hg hr φ Y
  have hraw := raw_sum hg hr φ Y
  rw [show (U.proj Y) = y from hY] at hraw
  change g.Q φ y x = ∑ k ∈ s.block, if T.proj (s.mat *ᵥ Y + k) = x then s.weight k else 0
  by_cases hx : x ∈ g.block y
  · obtain ⟨k,hk,he⟩ := hbij.2.2 (by rw [hY]; exact hx)
    rw [Finset.sum_eq_single k, ite_eq_left he, Grid.Q, ← hY, ← he,
      digit_site_raw hg hr φ Y k hk, raw_sum hg hr φ Y, StepGrid.weight]
    · intro b hb hne
      rw [ite_eq_right (fun h => hne (hbij.2.1 hb hk (h.trans he.symm)))]
    · exact fun h => (h hk).elim
  · have hzero : g.raw φ y x = 0 := by
      have hn : g.index x ≠ y := by simpa [Grid.block] using hx
      simp [Grid.raw, hn]
    rw [Grid.Q, hzero, zero_div]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    apply ite_eq_right
    intro he
    apply hx
    rw [← hY, ← he]
    exact hbij.1 hk

end SigmaModel.PredFinite


