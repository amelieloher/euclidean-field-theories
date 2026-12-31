module

public import YMFlow.M3.Proofs.Compare.Loc3
public import YMFlow.Lib.LatticeSym.RS1
public import YMFlow.M3.Proofs.Compare.TV
public import YMFlow.M3.Proofs.Compare.Der

/-!
# l.compare: the weight `χ_R(y - y') - χ_R(m - m')` (Step 2, B:724-728)

The cubic graph has the weight `χ_R` at the difference of the centres of its vertices, the variation (e.var) the
weight `χ_R` at the difference of the ends of the line `0`. Both differ from the difference `x` of the cell points by
at most the spreads of the vertices; hence the difference of the weights is at most `L R⁻¹(1 + d)` and vanishes
unless `R - 6(1 + d) ≤ |x| ≤ 2R + 6(1 + d)` (`wd_bd`, `wd_supp`): l.twovertices (i) with `Ψ = R⁻¹` (`cub_wd`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

theorem cfgDist_nonneg {k : ℕ} (c : Fin (k + 1) → JSlot N) : 0 ≤ cfgDist b c :=
  (YMFlow.Lib.Misc.enorm4_nonneg _).trans (YMFlow.Lib.LatticeSym.cfgDist_ge c 0)

theorem ptR_sub (p q : Pt ℤ) : ptR (p - q) = ptR p - ptR q := by
  rw [sub_eq_add_neg, YMFlow.Lib.Misc.ptR_add, YMFlow.Lib.Misc.ptR_neg, ← sub_eq_add_neg]

theorem enorm4_sub_le (x y : Dir → ℝ) : enorm4 (x - y) ≤ enorm4 x + enorm4 y := by
  have h := YMFlow.Lib.Taylor.enorm4_add_le x (-y)
  rwa [← sub_eq_add_neg, YMFlow.Lib.Taylor.enorm4_neg] at h

/-- The centre of a vertex. -/
@[expose] def cen (b : ℕ) (c : Fin (0 + 3) → JSlot N) : Dir → ℝ :=
  (1 / 3 : ℝ) • ((jointSiteSites b).pos (c 0).1 + (jointSiteSites b).pos (c 1).1 + (jointSiteSites b).pos (c 2).1)

theorem cen_le (c : Fin (0 + 3) → JSlot N) : enorm4 (cen b c - ptR (sCellPt b (c 0).1)) ≤ cfgDist b c := by
  set x := ptR (sCellPt b (c 0).1)
  set q := fun r => (jointSiteSites b).pos (c r).1
  have e : cen b c - x = (1 / 3 : ℝ) • ((q 0 - x) + (q 1 - x) + (q 2 - x)) := by
    funext k
    simp only [cen, q, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e, YMFlow.Lib.Misc.enorm4_smul (by norm_num)]
  have h1 := YMFlow.Lib.Taylor.enorm4_add_le (q 0 - x + (q 1 - x)) (q 2 - x)
  have h2 := YMFlow.Lib.Taylor.enorm4_add_le (q 0 - x) (q 1 - x)
  have a0 : enorm4 (q 0 - x) ≤ cfgDist b c := YMFlow.Lib.LatticeSym.cfgDist_ge c 0
  have a1 : enorm4 (q 1 - x) ≤ cfgDist b c := YMFlow.Lib.LatticeSym.cfgDist_ge c 1
  have a2 : enorm4 (q 2 - x) ≤ cfgDist b c := YMFlow.Lib.LatticeSym.cfgDist_ge c 2
  linarith

/-- The difference of the cell points. -/
@[expose] def cdx (b : ℕ) {k₁ k₂ : ℕ} (c₁ : Fin (k₁ + 3) → JSlot N) (c₂ : Fin (k₂ + 3) → JSlot N) : Dir → ℝ := ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)

theorem near_cdx {k₁ k₂ : ℕ} {y₁ y₂ : Dir → ℝ} {c₁ : Fin (k₁ + 3) → JSlot N} {c₂ : Fin (k₂ + 3) → JSlot N}
    (h₁ : enorm4 (y₁ - ptR (sCellPt b (c₁ 0).1)) ≤ cfgDist b c₁) (h₂ : enorm4 (y₂ - ptR (sCellPt b (c₂ 0).1)) ≤ cfgDist b c₂) :
    enorm4 (y₁ - y₂ - cdx b c₁ c₂) ≤ 2 * max (cfgDist b c₁) (cfgDist b c₂) := by
  have e : y₁ - y₂ - cdx b c₁ c₂ = (y₁ - ptR (sCellPt b (c₁ 0).1)) - (y₂ - ptR (sCellPt b (c₂ 0).1)) := by
    rw [cdx, ptR_sub]; abel
  rw [e]
  have := enorm4_sub_le (y₁ - ptR (sCellPt b (c₁ 0).1)) (y₂ - ptR (sCellPt b (c₂ 0).1))
  linarith [le_max_left (cfgDist b c₁) (cfgDist b c₂), le_max_right (cfgDist b c₁) (cfgDist b c₂)]

/-- The two arguments of the weights. -/
theorem args_near (c₁ c₂ : Fin (0 + 3) → JSlot N) :
    enorm4 (cen b c₁ - cen b c₂ - cdx b c₁ c₂) ≤ 2 * max (cfgDist b c₁) (cfgDist b c₂) ∧
    enorm4 ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1 - cdx b c₁ c₂) ≤
      2 * max (cfgDist b c₁) (cfgDist b c₂) :=
  ⟨near_cdx (cen_le c₁) (cen_le c₂), near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge c₁ 0) (YMFlow.Lib.LatticeSym.cfgDist_ge c₂ 0)⟩

theorem wTV_wC (ψ : (Dir → ℝ) → ℝ) (c₁ c₂ : Fin (0 + 3) → JSlot N) :
    wTV (wC b ψ) c₁ c₂ = ψ (cen b c₁ - cen b c₂) := rfl

theorem wTV_wL (ψ : (Dir → ℝ) → ℝ) (c₁ c₂ : Fin (0 + 3) → JSlot N) :
    wTV (wL b ψ) c₁ c₂ = ψ ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1) := rfl

/-- The difference of the two weights. -/
@[expose] def wD (b : ℕ) (ψ : (Dir → ℝ) → ℝ) (s : I6 → JSite) : ℝ := wC b ψ s - wL b ψ s

theorem one_le_rpow_six {M : ℝ} (hM : 0 ≤ M) : 1 + M ≤ (1 + M) ^ (6 : ℝ) := by
  have h1 : (1 : ℝ) ≤ 1 + M := by linarith
  calc 1 + M = (1 + M) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + M) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

variable {χ : ℝ → ℝ}

/-- **The difference of the weights is at most `L R⁻¹(1 + d)`.** -/
theorem wd_bd (hχ : IsCutoff χ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ R (c₁ c₂ : Fin (0 + 3) → JSlot N), 2 ≤ R →
    |wTV (wD b (chiR χ R)) c₁ c₂| ≤ L * R⁻¹ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ (6 : ℝ) := by
  obtain ⟨L, hL, h⟩ := YMFlow.Lib.Misc.chiR_sub_le hχ
  refine ⟨4 * L, by positivity, fun R c₁ c₂ hR => ?_⟩
  have hR0 : 0 < R := by linarith
  set M := max (cfgDist b c₁) (cfgDist b c₂)
  have hM : 0 ≤ M := (cfgDist_nonneg c₁).trans (le_max_left _ _)
  obtain ⟨a1, a2⟩ := args_near (b := b) c₁ c₂
  have hd : enorm4 (cen b c₁ - cen b c₂ - ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1)) ≤ 4 * M := by
    have := enorm4_tri (cen b c₁ - cen b c₂) (cdx b c₁ c₂) ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1)
    rw [← YMFlow.Lib.Misc.enorm4_sub_comm (cdx b c₁ c₂)] at this
    linarith
  have h1 := h R hR0 (cen b c₁ - cen b c₂) ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1)
  have h6 := one_le_rpow_six hM
  show |wTV (wC b (chiR χ R)) c₁ c₂ - wTV (wL b (chiR χ R)) c₁ c₂| ≤ _
  rw [wTV_wC, wTV_wL]
  refine h1.trans ?_
  rw [div_eq_mul_inv]
  have hRi : 0 < R⁻¹ := inv_pos.2 hR0
  calc L * enorm4 (cen b c₁ - cen b c₂ - ((jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1)) * R⁻¹
      ≤ L * (4 * M) * R⁻¹ := by gcongr
    _ ≤ 4 * L * R⁻¹ * (1 + M) ^ (6 : ℝ) := by nlinarith [mul_nonneg hL hRi.le]

/-- **The difference of the weights vanishes outside the annulus.** -/
theorem wd_supp (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (c₁ c₂ : Fin (0 + 3) → JSlot N)
    (h : wTV (wD b (chiR χ R)) c₁ c₂ ≠ 0) :
    R - 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤ enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
      enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤ 2 * R + 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂)) := by
  have hR0 : 0 < R := by linarith
  set M := max (cfgDist b c₁) (cfgDist b c₂)
  have hM : 0 ≤ M := (cfgDist_nonneg c₁).trans (le_max_left _ _)
  obtain ⟨a1, a2⟩ := args_near (b := b) c₁ c₂
  set y := cen b c₁ - cen b c₂
  set y' := (jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1
  set x := cdx b c₁ c₂
  have h' : chiR χ R y - chiR χ R y' ≠ 0 := h
  obtain ⟨b1, b2⟩ := YMFlow.Lib.Misc.chiR_ne_annulus hχ hR0 h'
  have t1 := enorm4_tri y x y'
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm x y'] at t1
  have t2 := YMFlow.Lib.Misc.enorm4_le_add y x
  have t3 := YMFlow.Lib.Misc.enorm4_le_add x y
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm x y] at t3
  show R - 6 * (1 + M) ≤ enorm4 x ∧ enorm4 x ≤ 2 * R + 6 * (1 + M)
  constructor <;> linarith

end YMFlow.M3.Proofs.Compare
