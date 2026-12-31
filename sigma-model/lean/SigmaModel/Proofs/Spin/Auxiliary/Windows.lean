module

public import SigmaModel.Statements.Spin.Geometry
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Ring

/-!
# Auxiliary windows
`SpinAuxWindows.Stmt`, L3291–L3295, L3314, L3358–L3360 and L5194–L5210.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem window_iff {o y : Lattice} {r : ℕ} :
    y ∈ spinWindow o r ↔ ∀ μ, o μ - (r : ℤ) ≤ y μ ∧ y μ ≤ o μ + r := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem ordinary_coords (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (μ : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ x) μ = (L : ℤ) * x μ ∧
    (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  constructor
  · fin_cases μ <;>
      simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs (i : Fin 2) : (ordinaryGrid φ L).slope x i + (L : ℤ) ^ 2 =
      L * (2 * x i + 1) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases i
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ) ^ 2 = _
      rw [a]
      simp [ordinaryGrid]
      ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ) ^ 2 = _
      rw [b]
      simp [ordinaryGrid]
      ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
  rw [hs, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring,
    Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

private theorem radius_large {a b : ℝ} {N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hb : (N : ℝ) ≤ Real.log b) : N ≤ spinRadius a b := by
  have hlog : 1 ≤ Real.log b := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hb
  have hp : Real.log b ≤ Real.log b ^ 10 := by
    calc
      Real.log b = Real.log b ^ 1 := (pow_one _).symm
      _ ≤ Real.log b ^ 10 := pow_le_pow_right₀ hlog (by decide)
  have hs : (N : ℝ) ≤ (⌈Real.log b ^ 10⌉₊ : ℝ) :=
    hb.trans (hp.trans (Nat.le_ceil _))
  apply (Nat.cast_le (α := ℝ)).mp
  change (N : ℝ) ≤ (⌈a * (⌈Real.log b ^ 10⌉₊ : ℝ)⌉₊ : ℝ)
  calc
    (N : ℝ) ≤ (⌈Real.log b ^ 10⌉₊ : ℝ) := hs
    _ ≤ a * (⌈Real.log b ^ 10⌉₊ : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _ ≤ _ := Nat.le_ceil _

private theorem output_radius {a b b' : ℝ} {L : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hbb' : b ≤ b' ^ 2) (hL : 8192 ≤ L) :
    ⌈4 * (spinRadius a b : ℝ) / L⌉₊ ≤ spinOutputRadius a b' := by
  have hlog : Real.log b ≤ 2 * Real.log b' := by
    have h := Real.log_le_log (zero_lt_one.trans_le hb) hbb'
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  let N := ⌈Real.log b' ^ 10⌉₊
  let M := ⌈a / 2⌉₊
  have hpow : ⌈Real.log b ^ 10⌉₊ ≤ 1024 * N := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      Real.log b ^ 10 ≤ (2 * Real.log b') ^ 10 :=
        pow_le_pow_left₀ (Real.log_nonneg hb) hlog _
      _ = 1024 * Real.log b' ^ 10 := by rw [mul_pow]; norm_num
      _ ≤ 1024 * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hA : a ≤ 2 * (M : ℝ) := by
    have h := Nat.le_ceil (a / 2)
    change a / 2 ≤ (M : ℝ) at h
    linarith
  have hr : spinRadius a b ≤ 2048 * (M * N) := by
    apply Nat.ceil_le.mpr
    push_cast
    have h := mul_le_mul hA (show (⌈Real.log b ^ 10⌉₊ : ℝ) ≤ 1024 * (N : ℝ) by
      exact_mod_cast hpow) (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * (M : ℝ))
    linarith only [h]
  have hOut : spinOutputRadius a b' = M * N := by
    simp only [spinOutputRadius, spinRadius, one_mul, Nat.ceil_natCast, M, N]
  rw [hOut]
  apply Nat.ceil_le.mpr
  change 4 * (spinRadius a b : ℝ) / (L : ℝ) ≤ ((M * N : ℕ) : ℝ)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  apply (div_le_iff₀ hLpos).mpr
  have hr' : (spinRadius a b : ℝ) ≤ 2048 * ((M * N : ℕ) : ℝ) := by exact_mod_cast hr
  have hL' : (8192 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith only [hr', mul_le_mul_of_nonneg_right hL' (Nat.cast_nonneg (M * N))]

private theorem block_reach {L r : ℕ} (hL : 0 < L) :
    let k := ⌈4 * (r : ℝ) / L⌉₊
    4 * r ≤ L * k ∧ L * k ≤ 4 * r + L := by
  intro k
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlo : 4 * (r : ℝ) / L ≤ (k : ℝ) := Nat.le_ceil _
  have hup : (k : ℝ) < 4 * (r : ℝ) / L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₁ := (div_le_iff₀ hL').mp hlo
  have h₂ : (k : ℝ) * L < 4 * (r : ℝ) + L := by
    apply (lt_div_iff₀ hL').mp
    convert hup using 1
    rw [add_div, div_self hL'.ne']
  constructor
  · exact_mod_cast (mul_comm (k : ℝ) (L : ℝ) ▸ h₁)
  · exact_mod_cast (mul_comm (k : ℝ) (L : ℝ) ▸ h₂.le)

private theorem square_lift_range (m : ℕ) [NeZero m] (x : Site m m) (μ : Fin 2) :
    -(m : ℤ) < (Periods.square m m).lift x μ * 2 ∧
      (Periods.square m m).lift x μ * 2 ≤ m := by
  fin_cases μ
  · exact ZMod.valMinAbs_mem_Ioc x.1
  · exact ZMod.valMinAbs_mem_Ioc x.2

private theorem square_lift_proj (m : ℕ) [NeZero m] (x : Lattice)
    (h : ∀ μ, -(m : ℤ) < x μ * 2 ∧ x μ * 2 ≤ m) :
    (Periods.square m m).lift ((Periods.square m m).proj x) = x := by
  funext μ
  fin_cases μ
  · exact (ZMod.valMinAbs_spec (x 0 : ZMod m) (x 0)).mpr ⟨rfl, h 0⟩
  · exact (ZMod.valMinAbs_spec (x 1 : ZMod m) (x 1)).mpr ⟨rfl, h 1⟩

private theorem auxiliary_output {L r R : ℕ} [NeZero L]
    (hR : ⌈4 * (r : ℝ) / L⌉₊ ≤ R) (O : Lattice) (Y : (spinAux L r).Grp 1) :
    O + ((spinAux L r).per 1).lift Y ∈ spinWindow O R := by
  apply window_iff.mpr
  intro μ
  let v := ((spinAux L r).per 1).lift Y μ
  have h : -(towerSide L (spinAuxSide L r) 1 1 : ℤ) < v * 2 ∧
      v * 2 ≤ towerSide L (spinAuxSide L r) 1 1 :=
    square_lift_range (towerSide L (spinAuxSide L r) 1 1) Y μ
  simp only [towerSide, Nat.sub_self, pow_zero, one_mul, spinAuxSide,
    Nat.cast_succ, Nat.cast_mul] at h
  change O μ - (R : ℤ) ≤ O μ + v ∧ O μ + v ≤ O μ + R
  omega

private theorem block_offset (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (μ : Fin 2) :
    let v := x μ - ((ordinaryGrid φ L).mat *ᵥ (ordinaryGrid φ L).index x) μ
    0 ≤ v ∧ v < (L : ℤ) := by
  intro v
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hv : v = x μ % (L : ℤ) := by
    dsimp [v]
    rw [(ordinary_coords φ hL _ μ).1, (ordinary_coords φ hL _ μ).2, Int.emod_def]
  rw [hv]
  exact ⟨Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩

private theorem input_lift_interior {L r : ℕ} [NeZero L] (φ : ℝ → ℝ) (hL : 0 < L)
    (hr : L ≤ r) {o y : Lattice} (hy : y ∈ spinWindow o (3 * r)) :
    let g := ordinaryGrid φ L
    let O := g.index o
    let X := spinAux L r
    SpinAuxiliary.inputLift g O ((X.per 0).proj (y - g.mat *ᵥ O)) = y := by
  intro g O X
  let k := ⌈4 * (r : ℝ) / L⌉₊
  let v := y - g.mat *ᵥ O
  let Y := g.index v
  have hkNat : 4 * r ≤ L * k := (block_reach hL (r := r)).1
  have hk : (4 : ℤ) * r ≤ (L : ℤ) * k := by exact_mod_cast hkNat
  have hv (μ : Fin 2) : -(3 * (r : ℤ)) ≤ v μ ∧ v μ < 3 * (r : ℤ) + L := by
    obtain ⟨h₁, h₂⟩ := window_iff.mp hy μ
    obtain ⟨h₃, h₄⟩ := block_offset φ hL o μ
    change 0 ≤ o μ - (g.mat *ᵥ O) μ at h₃
    change o μ - (g.mat *ᵥ O) μ < (L : ℤ) at h₄
    change -(3 * (r : ℤ)) ≤ y μ - (g.mat *ᵥ O) μ ∧
      y μ - (g.mat *ᵥ O) μ < 3 * (r : ℤ) + L
    push_cast at h₁ h₂
    omega
  have hfine : (X.per 0).lift ((X.per 0).proj v) = v := by
    apply square_lift_proj
    intro μ
    have hs : (towerSide L (spinAuxSide L r) 1 0 : ℤ) = 2 * ((L : ℤ) * k) + L := by
      simp [towerSide, spinAuxSide, k]
      ring
    change -(towerSide L (spinAuxSide L r) 1 0 : ℤ) < v μ * 2 ∧
      v μ * 2 ≤ (towerSide L (spinAuxSide L r) 1 0 : ℤ)
    rw [hs]
    have := hv μ
    omega
  have hcoarse : (X.per 1).lift ((X.per 1).proj Y) = Y := by
    apply square_lift_proj
    intro μ
    have hs : (towerSide L (spinAuxSide L r) 1 1 : ℤ) = 2 * (k : ℤ) + 1 := by
      simp [towerSide, spinAuxSide, k]
    change -(towerSide L (spinAuxSide L r) 1 1 : ℤ) < Y μ * 2 ∧
      Y μ * 2 ≤ (towerSide L (spinAuxSide L r) 1 1 : ℤ)
    rw [hs]
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    have hY : Y μ = v μ / (L : ℤ) := (ordinary_coords φ hL _ μ).2
    have hlo : -(k : ℤ) ≤ Y μ := by
      rw [hY, Int.le_ediv_iff_mul_le hL']
      rw [neg_mul, mul_comm (k : ℤ)]
      have := (hv μ).1
      omega
    have hup : Y μ ≤ k := by
      rw [hY, Int.ediv_le_iff_le_mul hL']
      rw [mul_comm (k : ℤ)]
      have := (hv μ).2
      omega
    omega
  change SpinAuxiliary.inputLift g O ((X.per 0).proj v) = y
  unfold SpinAuxiliary.inputLift
  change g.mat *ᵥ (O + (X.per 1).lift ((X.per 1).proj
    (g.index ((X.per 0).lift ((X.per 0).proj v))))) +
      ((X.per 0).lift ((X.per 0).proj v) -
        g.mat *ᵥ g.index ((X.per 0).lift ((X.per 0).proj v))) = y
  rw [hfine, hcoarse]
  rw [Matrix.mulVec_add]
  dsimp only [v]
  abel

private theorem input_lift_range {L r : ℕ} [NeZero L] (φ : ℝ → ℝ) (hL : 0 < L)
    (hr : 2 * L ≤ r) (o : Lattice) (x : (spinAux L r).Grp 0) :
    let g := ordinaryGrid φ L
    SpinAuxiliary.inputLift g (g.index o) x ∈ spinWindow o (6 * r) := by
  intro g
  let X := spinAux L r
  let k := ⌈4 * (r : ℝ) / L⌉₊
  let v := (X.per 0).lift x
  let Y := g.index v
  let u := (X.per 1).lift ((X.per 1).proj Y)
  let O := g.index o
  have hu : u ∈ spinWindow 0 k := by
    simpa only [zero_add] using auxiliary_output (L := L) (r := r) (R := k)
      le_rfl 0 ((X.per 1).proj Y)
  have hkNat : L * k ≤ 4 * r + L := (block_reach hL (r := r)).2
  have hk : (L : ℤ) * k ≤ 4 * (r : ℤ) + L := by exact_mod_cast hkNat
  refine window_iff.mpr fun μ => ?_
  let a := (g.mat *ᵥ O) μ
  let b := v μ - (g.mat *ᵥ Y) μ
  have ha : 0 ≤ o μ - a ∧ o μ - a < (L : ℤ) := block_offset φ hL o μ
  have hb : 0 ≤ b ∧ b < (L : ℤ) := block_offset φ hL v μ
  have hL' : (0 : ℤ) ≤ L := Int.natCast_nonneg _
  have hu' : -(k : ℤ) ≤ u μ ∧ u μ ≤ k := by
    simpa using window_iff.mp hu μ
  have hlo : -((L : ℤ) * k) ≤ (L : ℤ) * u μ := by
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hu'.1 hL'
  have hup : (L : ℤ) * u μ ≤ (L : ℤ) * k :=
    mul_le_mul_of_nonneg_left hu'.2 hL'
  have hcoord : (SpinAuxiliary.inputLift g O x) μ = a + (L : ℤ) * u μ + b := by
    change (g.mat *ᵥ (O + u) + (v - g.mat *ᵥ Y)) μ = _
    rw [Matrix.mulVec_add]
    simp only [Pi.add_apply, Pi.sub_apply, a, b, show (g.mat *ᵥ u) μ = (L : ℤ) * u μ
      from (ordinary_coords φ hL u μ).1]
  rw [hcoord]
  push_cast
  omega

private theorem boundary_strip {r : ℕ} {o y z : Lattice} (hy : y ∈ spinWindow o r)
    (hz : z ∉ spinWindow o (3 * r)) :
    2 * r ≤ max (z 0 - y 0).natAbs (z 1 - y 1).natAbs := by
  by_contra! h
  apply hz
  refine window_iff.mpr fun μ => ?_
  have hm (i : Fin 2) : (z i - y i).natAbs < 2 * r := by
    fin_cases i
    · exact (le_max_left _ _).trans_lt h
    · exact (le_max_right _ _).trans_lt h
  have habs : |z μ - y μ| < 2 * (r : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hm μ
  obtain ⟨h₁, h₂⟩ := abs_lt.mp habs
  obtain ⟨h₃, h₄⟩ := window_iff.mp hy μ
  push_cast
  omega

private theorem projection_inj {G : Type} [AddCommGroup G] (T : Periods G)
    {o : Lattice} {r : ℕ} (hr : 0 < r) (hT : T.Long (24 * (r : ℝ))) :
    Set.InjOn T.proj (spinWindow o (6 * r)) := by
  intro x hx y hy hxy
  by_contra hne
  have hp : T.proj (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hlong := hT (x - y) (sub_ne_zero.mpr hne) hp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h (μ : Fin 2) : |((x - y) μ : ℝ)| ≤ 12 * (r : ℝ) := by
    obtain ⟨hx₁, hx₂⟩ := window_iff.mp hx μ
    obtain ⟨hy₁, hy₂⟩ := window_iff.mp hy μ
    have h' : |x μ - y μ| ≤ 12 * (r : ℤ) := by
      apply abs_le.mpr
      push_cast at hx₁ hx₂ hy₁ hy₂
      omega
    exact_mod_cast h'
  have hs (μ : Fin 2) : ((x - y) μ : ℝ) ^ 2 ≤ (12 * (r : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ) 2
  have he : euclNorm (x - y) ≤ 18 * (r : ℝ) := by
    unfold euclNorm
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 18 * r)]
    apply Real.sqrt_le_sqrt
    nlinarith only [hs 0, hs 1, sq_nonneg (r : ℝ)]
  linarith

/-- The auxiliary block square fits inside the enlarged output window and has the
required input margin, L3295 and L5196. -/
theorem SpinAuxWindows.proof : SpinAuxWindows.Stmt := by
  intro φ _
  refine ⟨8192, by decide, ?_⟩
  intro L _ hL a K ha _hK
  let b₀ := max (K + 2) (Real.exp (2 * (L : ℝ)))
  have hLpos : 0 < L := by omega
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hb₀ : 1 < b₀ := by
    exact (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * (L : ℝ))).trans_le
      (le_max_right _ _)
  refine ⟨b₀, hb₀, ?_⟩
  intro b b' hb hb' hdist g r X o O S S' lift
  have hb1 : 1 < b := hb₀.trans_le hb
  have hlog : ((2 * L : ℕ) : ℝ) ≤ Real.log b := by
    push_cast
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hb1)).mpr
    exact (le_max_right _ _).trans hb
  have hr : 2 * L ≤ r := radius_large ha (by omega) hlog
  have hrpos : 0 < r := by omega
  have hb2 : b ≤ b' ^ 2 := by
    have h₁ : K + 2 ≤ b' := (le_max_left _ _).trans hb'
    have h₂ := (abs_le.mp hdist).1
    have h₃ : 2 ≤ b' := by linarith
    have hs := mul_nonneg (sub_nonneg.mpr h₃) (by linarith : 0 ≤ b')
    nlinarith
  have hrout := output_radius ha hb1.le hb2 hL
  refine ⟨auxiliary_output hrout O, ?_, input_lift_range φ hLpos hr o, ?_, ?_⟩
  · intro y hy
    apply input_lift_interior φ hLpos (by omega : L ≤ r)
    refine window_iff.mpr fun μ => ?_
    obtain ⟨h₁, h₂⟩ := window_iff.mp hy μ
    push_cast
    omega
  · intro y hy z hz
    refine boundary_strip hy (fun h => hz ?_)
    refine ⟨(X.per 0).proj (z - g.mat *ᵥ O), ?_⟩
    exact input_lift_interior φ hLpos (by omega : L ≤ r) h
  · intro G _ T hT
    exact projection_inj T hrpos hT

end SigmaModel
