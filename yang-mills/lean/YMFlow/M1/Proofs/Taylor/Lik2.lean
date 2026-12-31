module

public import YMFlow.M1.Proofs.Taylor.Lik1
public import YMFlow.M1.Proofs.Taylor.TbarFacts
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor10

/-!
# The likelihood term of one coarse link as a fixed function (for Statement 6.5)

`lik_f(A', b') = s⁻² ρ(exp(s b') Q_f(exp(sA'))⁻¹) - ½ |b' - (T̄A')_f|² = likFun f.2 s (T_f (A', b'))`, with
`likFun i s w = s⁻² (2N)⁻¹ sqDiff (phi i) (s w)` and `T_f` linear of norm at most `1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {ε : ℝ}

/-- The restriction of `θ_z per a` to the links of the ball: a linear map of norm at most `1`. -/
def lamF (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) : Field (Torus L) (Lie N) →L[ℝ] Lib.Taylor.Cc K :=
  ContinuousLinearMap.pi fun g => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N)
    (projLink L (g.1.1 + z, g.1.2))

theorem lamF_apply (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) (a : Field (Torus L) (Lie N))
    (g : Lib.Taylor.XB K) : lamF K L z a g = a (projLink L (g.1.1 + z, g.1.2)) := rfl

theorem norm_lamF_le (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) (a : Field (Torus L) (Lie N)) :
    ‖lamF K L z a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun _ => norm_le_pi_norm a _

/-- `T_f (a, b) = (Λ_f a, b)`. -/
def Tf (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) :
    (Field (Torus L) (Lie N) × Lie N) →L[ℝ] Wp K :=
  ((lamF K L z).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

theorem norm_Tf_le (K : Construction N ε) (L : ℕ+) (z : Pt ℤ) (w : Field (Torus L) (Lie N) × Lie N) :
    ‖Tf K L z w‖ ≤ ‖w‖ := by
  refine max_le ((norm_lamF_le K L z w.1).trans (le_max_left _ _)) (le_max_right _ _)

/-- `likFun_i(s, w) = s⁻² (2N)⁻¹ Σ_j (φ_j(s w)² - (Dφ_j(0)(s w))²)`. -/
def likFun (K : Construction N ε) (i : Dir) (s : ℝ) (w : Wp K) : ℝ :=
  s⁻¹ ^ 2 * ((2 * (N : ℝ))⁻¹ * sqDiff (phi K i) (s • w))

variable {K : Construction N ε}

/-- The entries of `Q_f(exp a)` are `q̂_i(Λ_f a)` (locality of `q_i`). -/
theorem Qf_entries (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (a : Field (Torus (F.side m)) (Lie N))
    (f : Link (Torus (F.side (m + 1)))) :
    (fun s t => ((F.Qf m hm1 (expField a) f : SU N) : Matrix (Fin N) (Fin N) ℂ) s t) =
      Lib.Taylor.qhat K f.2 (lamF K (F.side m) (coarseZ K.b (liftPt f.1)) a) := by
  have h : F.Qf m hm1 (expField a) f =
      K.q f.2 (expMul (extendZero (Lib.Taylor.XB K) (lamF K (F.side m) (coarseZ K.b (liftPt f.1)) a)) 1) := by
    unfold Flow.Qf
    refine K.q_local f.2 _ _ fun g hg => ?_
    have hgm : g ∈ Lib.Taylor.XB K := Lib.Taylor.mem_ballLinks_of_ldist hg
    simp only [translate, periodic, expField, expMul, Lib.Taylor.extendZero_mem _ hgm, Pi.one_apply, mul_one]
    rfl
  unfold Lib.Taylor.qhat chartSU
  rw [h]

theorem sum_phi_sq (i : Dir) (w : Wp K) :
    ∑ j, phi K i j w ^ 2 = ∑ s, ∑ t, ‖Psi K i w s t‖ ^ 2 := by
  rw [← sum_compL_sq]
  exact Finset.sum_congr rfl fun j _ => by rw [phi_eq_compL]

/-- `ρ(exp b Q_f(exp a)⁻¹) = (2N)⁻¹ Σ_j φ_j(T_f(a,b))²`. -/
theorem rho_eq_phi (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (a : Field (Torus (F.side m)) (Lie N)) (b : Lie N) (f : Link (Torus (F.side (m + 1)))) :
    rho (expSU b * (F.Qf m hm1 (expField a) f)⁻¹) =
      (2 * (N : ℝ))⁻¹ * ∑ j, phi K f.2 j (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (a, b)) ^ 2 := by
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  rw [Lib.Series.rho_mul_inv hN, sum_phi_sq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have := congrFun (congrFun (Qf_entries F m hm1 a f) s) t
  simp only [Psi, Tf, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [← this]

theorem TbarT_eq_ext (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (a : Field (Torus (F.side m)) (Lie N))
    (f : Link (Torus (F.side (m + 1)))) :
    F.TbarT m hm1 a f = Tbar K.b K.r K.R₀ K.ψ
      (extendZero (Lib.Taylor.XB K) (lamF K (F.side m) (coarseZ K.b (liftPt f.1)) a)) ((0 : Pt ℤ), f.2) := by
  rw [TbarT_eq]
  obtain ⟨y, i⟩ := f
  show Tbar K.b K.r K.R₀ K.ψ (periodic (F.side m) a) (liftPt y, i) = _
  rw [← TbarM_eq_Tbar, ← Lib.Misc.TbarM_translate, TbarM_eq_Tbar]
  refine Lib.Misc.Tbar_local K i _ _ fun g hg => ?_
  rw [Lib.Taylor.extendZero_mem _ hg]
  rfl

/-- `½ |b - (T̄a)_f|² = (2N)⁻¹ Σ_j (Dφ_j(0) T_f(a,b))²`. -/
theorem half_norm_eq_dphi (hSU : Facts.SU.Stmt N) (hED : Facts.Calc.ExpDerivStmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (a : Field (Torus (F.side m)) (Lie N)) (b : Lie N) (f : Link (Torus (F.side (m + 1)))) :
    ‖b - F.TbarT m hm1 a f‖ ^ 2 / 2 = (2 * (N : ℝ))⁻¹ * ∑ j,
      (fderiv ℝ (phi K f.2 j) 0 (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (a, b))) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := K.two_le_N; omega)
  have h1 : ∀ j, fderiv ℝ (phi K f.2 j) 0 (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (a, b)) =
      compL N j (fun s t => (b - F.TbarT m hm1 a f).mat s t) := by
    intro j
    rw [fderiv_phi_zero K hSU hED hEB f.2 j]
    congr 1
    funext s t
    simp only [Tf, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [fderiv_qhat_zero K hSU hEB, TbarT_eq_ext F m hm1 a f]
    rfl
  simp only [h1]
  rw [sum_compL_sq, Lib.SUChart.lie_norm_sq]
  field_simp

/-- The likelihood term of the coarse link `f`, as a function of the fixed map `likFun`. -/
theorem lik_eq (hSU : Facts.SU.Stmt N) (hED : Facts.Calc.ExpDerivStmt N)
    (hEB : Facts.Calc.ExpBoundsStmt N) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) {s : ℝ} (hs : s ≠ 0)
    (A' : Field (Torus (F.side m)) (Lie N)) (b' : Lie N) (f : Link (Torus (F.side (m + 1)))) :
    s⁻¹ ^ 2 * rho (expSU (s • b') * (F.Qf m hm1 (expField (s • A')) f)⁻¹) -
        ‖b' - F.TbarT m hm1 A' f‖ ^ 2 / 2 =
      likFun K f.2 s (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (A', b')) := by
  rw [rho_eq_phi, half_norm_eq_dphi hSU hED hEB F m hm1 A' b' f]
  unfold likFun sqDiff
  have h1 : s • Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (A', b') =
      Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (s • A', s • b') := by
    rw [← map_smul]; rfl
  rw [h1, Finset.sum_sub_distrib, mul_sub, mul_sub]
  have h2 : ∀ j, fderiv ℝ (phi K f.2 j) 0
      (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (s • A', s • b')) =
      s * fderiv ℝ (phi K f.2 j) 0 (Tf K (F.side m) (coarseZ K.b (liftPt f.1)) (A', b')) := by
    intro j
    rw [← h1, map_smul, smul_eq_mul]
  simp only [h2, mul_pow, ← Finset.mul_sum]
  field_simp

end YMFlow.M1.Taylor
