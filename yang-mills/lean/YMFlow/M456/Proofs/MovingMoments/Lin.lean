module

public import YMFlow.M456.Proofs.MovingMoments.PartI
public import YMFlow.M456.Proofs.MovingMoments.Consts
public import YMFlow.Lib.Torus.PH1
public import YMFlow.Lib.Torus.Torus03

/-!
# l.movingmoments: the filtered linear solution at `r = 4s` (13:262, 13:270)

x.linearsolution and the `ℓ²` bound of x.filters (`‖ψ_j(K_m)f_{p,ξ}‖₂ ≤ Cj²`, `f_{p,ξ}` a local field) give
`LinHyp` at the radius `4s` for `j₀ ≤ s`, with `Λ = λ₀s⁴` ("so its $\ell^1$ norm is at most $C(1+r)^4$").
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ} {ε : ℝ}

/-- `f_{p,u_a}` is a local field around the corner of `p` (13:176), with the bound `4`. -/
theorem isLocal_testField (q : Plaq ℤ) (a : LieIdx N) :
    Filters.IsLocalField 4 q.1 (testField q (lieBasis N a)) := fun e => by
  refine ⟨?_, fun hne => ?_⟩
  · rw [testField, norm_smul, (lieBasis N).orthonormal.1 a, mul_one, Real.norm_eq_abs]
    exact YMFlow.Lib.Torus.abs_curlTest_le q e
  · have hc : curlTest q e ≠ 0 := fun h => hne (by rw [testField, h, zero_smul])
    by_contra hfar
    refine hc (YMFlow.Lib.Torus.curlTest_support q e fun hm => hfar ?_)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    have := (YMFlow.Lib.LatticeSym.pdist_comm' _ _).trans_le (pdist_plaq_link q k)
    have : ((pdist (q.links k).1 q.1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-- **The filtered linear solution at `r = 4s`** (x.linearsolution, x.filters): one `j₀`, `C_l ≥ 0`, `λ₀ ≥ 0`
with `LinHyp` at every level `m` and every `s ≥ j₀`, `Λ = λ₀s⁴`. -/
theorem exists_lin {K : Construction N ε} (hLS : LinearSolution.Stmt N ε K) (hF : Filters.Stmt N ε K) :
    ∃ (j₀ : ℕ) (Cl lam : ℝ), 1 ≤ j₀ ∧ 0 ≤ Cl ∧ 0 ≤ lam ∧ ∀ (m s : ℕ), j₀ ≤ s →
      LinHyp (Cm K.params m) (Kseq K.params m) (4 * s)
        (fun q a => LinearSolution.ftilde K j₀ m (4 * s) q (lieBasis N a)) Cl (lam * (s : ℝ) ^ 4) := by
  obtain ⟨j₀, Cl, hj₀, hlin⟩ := hLS
  obtain ⟨-, -, -, ν', c, j₁, -, -, -, hFB⟩ := hF
  obtain ⟨CF, hCF⟩ := hFB 4 (by norm_num)
  refine ⟨j₀, |Cl|, 4608 * |CF|, hj₀, abs_nonneg _, by positivity, fun m s hs => ?_⟩
  have hr : 2 * j₀ ≤ 4 * s := by omega
  have hj2 : 2 ≤ 4 * s / j₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hjr : 4 * s / j₀ ≤ 4 * s := Nat.div_le_self _ _
  have hr4 : (0 : ℝ) ≤ ((4 * s : ℕ) : ℝ) ^ (-4 : ℤ) := by positivity
  have hCl : Cl * ((4 * s : ℕ) : ℝ) ^ (-4 : ℤ) ≤ |Cl| * ((4 * s : ℕ) : ℝ) ^ (-4 : ℤ) :=
    mul_le_mul_of_nonneg_right (le_abs_self Cl) hr4
  refine ⟨fun q a e he => restrictBox_eq_zero _ e he, fun q a => ?_, fun q hq a => ?_,
    fun q hq a q' a' => ?_⟩
  · -- the `ℓ¹` bound
    have h2 := ((hCF m (4 * s / j₀) hj2 q.1).1 _ (isLocal_testField q a)).2.1
    have hX : ENNReal.ofReal ((CF * ((4 * s / j₀ : ℕ) : ℝ) ^ 2) ^ 2) =
        ENNReal.ofReal ((|CF| * ((4 * s / j₀ : ℕ) : ℝ) ^ 2) ^ 2) := by
      congr 1
      rw [mul_pow, mul_pow, sq_abs]
    rw [hX] at h2
    have h1 := sum_norm_restrictBox_le (4 * s) (by positivity) h2
    refine h1.trans ?_
    set t : ℝ := (s : ℝ)
    have ht : 1 ≤ t := Nat.one_le_cast.mpr (by omega)
    have hj : ((4 * s / j₀ : ℕ) : ℝ) ≤ 4 * t := by
      have : ((4 * s / j₀ : ℕ) : ℝ) ≤ ((4 * s : ℕ) : ℝ) := by exact_mod_cast hjr
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    have hc : (((4 * s : ℕ) : ℝ)) = 4 * t := by push_cast; ring
    rw [hc]
    have hj0 : (0 : ℝ) ≤ ((4 * s / j₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj2' : ((4 * s / j₀ : ℕ) : ℝ) ^ 2 ≤ 16 * t ^ 2 := by nlinarith
    have hb : (2 * (4 * t) + 1) ^ 2 ≤ 81 * t ^ 2 := by nlinarith
    have hA := abs_nonneg CF
    calc 2 * (2 * (4 * t) + 1) ^ 2 * (|CF| * ((4 * s / j₀ : ℕ) : ℝ) ^ 2)
        ≤ 2 * (81 * t ^ 2) * (|CF| * (16 * t ^ 2)) := by gcongr
      _ = 2592 * |CF| * t ^ 4 := by ring
      _ ≤ 4608 * |CF| * t ^ 4 := by gcongr; norm_num
  · exact ((hlin m (4 * s) hr q hq a).1).trans hCl
  · exact ((hlin m (4 * s) hr q hq a).2 q' a').trans hCl

end YMFlow.M456.Proofs.MovingMoments
