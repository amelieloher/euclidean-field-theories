module

public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Misc.Misc08

/-!
# l.localmatrix: the Hessian of `S_m` at a field, term by term

For admissible data with coefficient `α`, `S(V) = α (W(V) - W(1)) + Σ_X E_X(V)`. Its Hessian at a field `U`
of the torus is the bilinear form `phiS d U` (`bilinOf_vHess_S`):
`α Σ_z Σ'_X D²a_X(θ_z U)[θ_z B|_X, θ_z C|_X] + Σ_X D²E_X(U)[B|_X, C|_X]`, every second derivative in the
exponential chart (`d2`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow Filter Topology

variable {N : ℕ} {L : ℕ+}

/-- `θ_z per U`, a field of `ℤ⁴` read from a field of the torus. -/
@[expose] def thz {G : Type} (z : Pt (Torus L)) (U : Link (Torus L) → G) : Link ℤ → G :=
  translate (liftPt z) (periodic L U)

theorem thz_apply {G : Type} (z : Pt (Torus L)) (U : Link (Torus L) → G) (l : Link ℤ) :
    thz z U l = U (YMFlow.Lib.SUChart.tau L z l) := rfl

/-- The coordinates on the links of `X` of a field. -/
@[expose] def rX {R : Type} {M : Type} (X : Finset (Link R)) (B : Link R → M) : X → M := fun l => B l

/-- The second derivative in the chart at `V` along the links of `X`, as a bilinear expression. -/
@[expose] def d2 {R : Type} [CommRing R] [DecidableEq R] (h : Field R (SU N) → ℝ) (X : Finset (Link R))
    (V : Field R (SU N)) (p q : X → Lie N) : ℝ :=
  fderiv ℝ (fderiv ℝ (chart h X V)) 0 p q

section D2

variable {R : Type} [CommRing R] [DecidableEq R]

theorem d2_eq (h : Field R (SU N) → ℝ) (X : Finset (Link R)) (V : Field R (SU N)) (p q : X → Lie N) :
    d2 h X V p q = derivX h X V 2 ![p, q] := by
  unfold d2 derivX
  rw [iteratedFDeriv_two_apply]
  rfl

theorem abs_d2_le (h : Field R (SU N) → ℝ) (X : Finset (Link R)) (V : Field R (SU N)) (p q : X → Lie N) :
    |d2 h X V p q| ≤ ‖derivX h X V 2‖ * ‖p‖ * ‖q‖ := by
  rw [d2_eq, ← Real.norm_eq_abs]
  refine ((derivX h X V 2).le_opNorm _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_two, mul_assoc]
  rfl

theorem d2_add_left (h : Field R (SU N) → ℝ) (X : Finset (Link R)) (V : Field R (SU N))
    (p p' q : X → Lie N) : d2 h X V (p + p') q = d2 h X V p q + d2 h X V p' q := by
  unfold d2
  rw [map_add, _root_.add_apply]

theorem d2_smul_left (h : Field R (SU N) → ℝ) (X : Finset (Link R)) (V : Field R (SU N)) (r : ℝ)
    (p q : X → Lie N) : d2 h X V (r • p) q = r * d2 h X V p q := by
  unfold d2
  rw [map_smul, _root_.smul_apply, smul_eq_mul]

theorem d2_symm {h : Field R (SU N) → ℝ} {X : Finset (Link R)} {V : Field R (SU N)}
    (hc : ContDiffAt ℝ 2 (chart h X V) 0) (p q : X → Lie N) : d2 h X V p q = d2 h X V q p :=
  hc.isSymmSndFDerivAt (by simp) p q

theorem d2_zero_left (h : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (V : Field R (SU N)) (q : X → Lie N) : d2 h X V 0 q = 0 := by
  unfold d2; rw [map_zero]; rfl

theorem d2_zero_right (h : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (V : Field R (SU N)) (p : X → Lie N) : d2 h X V p 0 = 0 := by
  unfold d2; exact map_zero _

end D2

theorem norm_rX_le {R M : Type} [SeminormedAddCommGroup M] (X : Finset (Link R)) (B : Link R → M) {K : ℝ}
    (hK : 0 ≤ K) (hB : ∀ l, ‖B l‖ ≤ K) : ‖rX X B‖ ≤ K :=
  (pi_norm_le_iff_of_nonneg hK).2 fun l => hB l

/-- `t ↦ F(t b)` has `k`-th derivative `D^kF(0)[b,…,b]` at `0`. -/
theorem iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {k : ℕ}
    (hF : ContDiffAt ℝ k F 0) (b : E) :
    iteratedDeriv k (fun t : ℝ => F (t • b)) 0 = iteratedFDeriv ℝ k F 0 (fun _ => b) := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  let g : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ b
  have e1 : (fun t : ℝ => F (t • b)) = F ∘ g := by
    funext t; simp [g, ContinuousLinearMap.toSpanSingleton_apply]
  have hF' : ContDiffAt ℝ (k : ℕ) F (g 0) := by rw [map_zero]; exact hF
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at g hF' le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp [g]

section Line

variable {R : Type} [CommRing R] [DecidableEq R]

omit [CommRing R] in
theorem dep_expMul {f : Field R (SU N) → ℝ} {X : Finset (Link R)} (hdep : DependsOn f (X : Set (Link R)))
    (U : Field R (SU N)) (B : Field R (Lie N)) (t : ℝ) :
    f (HS.expMul (t • B) U) = chart f X U (t • rX X B) := by
  unfold chart
  refine hdep _ _ fun e he => ?_
  have he' : e ∈ X := Finset.mem_coe.1 he
  simp [HS.expMul, expMul, extendZero, he', rX]

/-- The Hessian of a function of the links of `X` is its second derivative in the chart. -/
theorem vHess_dep {f : Field R (SU N) → ℝ} {X : Finset (Link R)} [Fintype (Link R)]
    (hdep : DependsOn f (X : Set (Link R))) {U : Field R (SU N)} (hc : ContDiffAt ℝ 2 (chart f X U) 0)
    (B : Field R (Lie N)) :
    HS.vHess f U B = d2 f X U (rX X B) (rX X B) := by
  unfold HS.vHess
  simp only [dep_expMul hdep U B]
  rw [YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment hc, d2_eq]
  rfl

omit [CommRing R] in
theorem contDiffAt_dep {f : Field R (SU N) → ℝ} {X : Finset (Link R)} [Fintype (Link R)]
    (hdep : DependsOn f (X : Set (Link R))) {U : Field R (SU N)} {k : ℕ}
    (hc : ContDiffAt ℝ k (chart f X U) 0) (B : Field R (Lie N)) :
    ContDiffAt ℝ k (fun t : ℝ => f (HS.expMul (t • B) U)) 0 := by
  rw [show (fun t : ℝ => f (HS.expMul (t • B) U)) = fun t => chart f X U (t • rX X B) from
    funext (dep_expMul hdep U B)]
  have h0 : ContDiffAt ℝ k (chart f X U) ((0 : ℝ) • rX X B) := by rw [zero_smul]; exact hc
  exact h0.comp (f := fun t : ℝ => t • rX X B) (0 : ℝ) (contDiffAt_id.smul contDiffAt_const)

end Line

section Ray

/-- The term `(z, X)` of `W` along the ray `exp(sB)U`. -/
@[expose] def wt (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (z : Pt (Torus L)) (X : Finset (Link ℤ))
    (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) (s : ℝ) : ℝ :=
  a X (thz z (HS.expMul (s • B) U))

theorem thz_shift (z : Pt (Torus L)) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N))
    (s₀ s : ℝ) :
    thz z (HS.expMul ((s₀ + s) • B) U) = expMul (s • thz z B) (thz z (HS.expMul (s₀ • B) U)) := by
  funext l
  simp only [thz_apply, HS.expMul, expMul, Pi.smul_apply]
  rw [YMFlow.Lib.Torus.expSU_add_smul, mul_assoc]

variable {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}

theorem wt_eq (hdep : DependsOn (a X) (X : Set (Link ℤ))) (z : Pt (Torus L)) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) (s₀ s : ℝ) :
    wt a z X U B s = chart (a X) X (thz z (HS.expMul (s₀ • B) U)) ((s - s₀) • rX X (thz z B)) := by
  unfold wt
  conv_lhs => rw [show s = s₀ + (s - s₀) by ring, thz_shift]
  unfold chart
  refine hdep _ _ fun e he => ?_
  have he' : e ∈ X := Finset.mem_coe.1 he
  simp [expMul, extendZero, he', rX]

theorem contDiffAt_wt (hdep : DependsOn (a X) (X : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X) (z : Pt (Torus L)) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) (s₀ : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (wt a z X U B) s₀ := by
  rw [show wt a z X U B = fun s => chart (a X) X (thz z (HS.expMul (s₀ • B) U))
    ((s - s₀) • rX X (thz z B)) from funext (wt_eq hdep z U B s₀)]
  have h0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chart (a X) X (thz z (HS.expMul (s₀ • B) U)))
      ((s₀ - s₀) • rX X (thz z B)) := by rw [sub_self, zero_smul]; exact hsm _
  exact h0.comp (f := fun s : ℝ => (s - s₀) • rX X (thz z B)) s₀
    ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)

theorem iteratedDeriv_wt (hdep : DependsOn (a X) (X : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X) (z : Pt (Torus L)) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) (k : ℕ) (s₀ : ℝ) :
    iteratedDeriv k (wt a z X U B) s₀ =
      derivX (a X) X (thz z (HS.expMul (s₀ • B) U)) k (fun _ => rX X (thz z B)) := by
  set G : ℝ → ℝ := fun t => chart (a X) X (thz z (HS.expMul (s₀ • B) U)) (t • rX X (thz z B))
  have e1 : wt a z X U B = fun s => G (s - s₀) := funext (wt_eq hdep z U B s₀)
  rw [e1, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  exact iteratedDeriv_line ((hsm _).of_le (YMFlow.Lib.Taylor.le_smooth k)) _

theorem abs_iteratedDeriv_wt_le (hdep : DependsOn (a X) (X : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X) (hne : cNorm (a X) X 2 ≠ ⊤) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) {k : ℕ} (hk : k ≤ 2) (s₀ : ℝ) :
    |iteratedDeriv k (wt a z X U B) s₀| ≤ (cNorm (a X) X 2).toReal * (1 + ‖B‖) ^ 2 := by
  rw [iteratedDeriv_wt hdep hsm, ← Real.norm_eq_abs]
  refine ((ContinuousMultilinearMap.le_opNorm _ _)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb : ‖rX X (thz z B)‖ ≤ ‖B‖ :=
    norm_rX_le X _ (norm_nonneg _) fun l => norm_le_pi_norm B _
  exact mul_le_mul (YMFlow.Lib.SUChart.norm_derivX_le_toReal _ _ _ hk hne)
    ((pow_le_pow_left₀ (norm_nonneg _) hb k).trans
      (YMFlow.Lib.Taylor.pow_le_one_add_pow (norm_nonneg _) hk))
    (pow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg

end Ray

section W

variable {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_cNorm2 (W : LocalTerms N c Cj) (K : ℝ) :
    Summable fun X => (cNorm (W.a X) X 2).toReal * K :=
  (ENNReal.summable_toReal (YMFlow.Lib.Torus.cNorm_tsum_ne_top W 2)).mul_right _

theorem hsExpMul_zero (B : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    HS.expMul ((0 : ℝ) • B) U = U := by
  funext e
  simp [HS.expMul, YMFlow.Lib.SUChart.expSU_zero']

theorem tsum_wt (W : LocalTerms N c Cj) (z : Pt (Torus L)) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) :
    ContDiff ℝ 2 (fun s => ∑' X, wt W.a z X U B s) ∧
      iteratedDeriv 2 (fun s => ∑' X, wt W.a z X U B s) 0 =
        ∑' X, d2 (W.a X) X (thz z U) (rX X (thz z B)) (rX X (thz z B)) := by
  have h := YMFlow.Lib.Taylor.tsum_C2 (f := fun X => wt W.a z X U B)
    (u := fun X => (cNorm (W.a X) X 2).toReal * (1 + ‖B‖) ^ 2)
    (fun X => contDiff_iff_contDiffAt.2 fun s => (contDiffAt_wt (W.dep X) (W.smooth X) z U B s).of_le
      (by simpa using YMFlow.Lib.Taylor.le_smooth 2))
    (summable_cNorm2 W _)
    (fun X k s hk => abs_iteratedDeriv_wt_le (W.dep X) (W.smooth X) (YMFlow.Lib.Torus.cNorm_ne_top W 2 X)
      z U B hk s)
  refine ⟨h.1, ?_⟩
  rw [h.2 2 le_rfl 0]
  refine tsum_congr fun X => ?_
  rw [iteratedDeriv_wt (W.dep X) (W.smooth X), d2_eq, hsExpMul_zero]
  exact congrArg _ (Lib.Misc.fin2_const _)

theorem contDiffAt_onTorus_line (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) :
    ContDiffAt ℝ 2 (fun t : ℝ => W.onTorus (HS.expMul (t • B) U)) 0 :=
  ContDiffAt.sum fun z _ => (tsum_wt W z U B).1.contDiffAt

theorem vHess_onTorus (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess W.onTorus U B =
      ∑ z, ∑' X, d2 (W.a X) X (thz z U) (rX X (thz z B)) (rX X (thz z B)) := by
  unfold HS.vHess
  have e : (fun t : ℝ => W.onTorus (HS.expMul (t • B) U)) = fun t => ∑ z, ∑' X, wt W.a z X U B t := rfl
  rw [e, iteratedDeriv_fun_sum (fun z _ => (tsum_wt W z U B).1.contDiffAt)]
  exact Finset.sum_congr rfl fun z _ => (tsum_wt W z U B).2

end W

section S

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- `S(V) = α (W(V) - W(1)) + Σ_X E_X(V)` for admissible data with coefficient `α`. -/
@[expose] def Sd (d : AdmissibleData N c C Cj L α H) (V : Field (Torus L) (SU N)) : ℝ :=
  α * (d.W.onTorus V - d.W.onTorus (1 : Field (Torus L) (SU N))) + ∑ X, d.E X V

theorem contDiffAt_E_chart (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) : ContDiffAt ℝ 2 (chart (d.E X) X U) 0 :=
  (d.E_smooth X U).of_le (by norm_num)

theorem vHess_Sd (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B : Field (Torus L) (Lie N)) :
    HS.vHess (Sd d) U B =
      α * ∑ z, ∑' X, d2 (d.W.a X) X (thz z U) (rX X (thz z B)) (rX X (thz z B)) +
        ∑ X, d2 (d.E X) X U (rX X B) (rX X B) := by
  have hw := contDiffAt_onTorus_line d.W U B
  have hE : ∀ X ∈ Finset.univ, ContDiffAt ℝ 2 (fun t : ℝ => d.E X (HS.expMul (t • B) U)) 0 :=
    fun X _ => contDiffAt_dep (d.E_dep X) (contDiffAt_E_chart d X U) B
  have hW := vHess_onTorus d.W U B
  unfold HS.vHess at hW ⊢
  have e : (fun t : ℝ => Sd d (HS.expMul (t • B) U)) = fun t =>
      α * ((fun t : ℝ => d.W.onTorus (HS.expMul (t • B) U)) t - d.W.onTorus (1 : Field (Torus L) (SU N))) +
        ∑ X, (fun t : ℝ => d.E X (HS.expMul (t • B) U)) t := rfl
  rw [e, iteratedDeriv_fun_add (contDiffAt_const.mul (hw.sub contDiffAt_const)) (ContDiffAt.sum hE),
    iteratedDeriv_const_mul _ (hw.sub contDiffAt_const), iteratedDeriv_fun_sub hw contDiffAt_const,
    iteratedDeriv_const, iteratedDeriv_fun_sum hE, hW]
  simp only [OfNat.ofNat_ne_zero, if_false, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  have := vHess_dep (d.E_dep X) (contDiffAt_E_chart d X U) B
  unfold HS.vHess at this
  exact this

end S

section Phi

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- The bilinear form of the Hessian of `W` at `U`. -/
@[expose] def phiW (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (B B' : Field (Torus L) (Lie N)) :
    ℝ :=
  ∑ z, ∑' X, d2 (W.a X) X (thz z U) (rX X (thz z B)) (rX X (thz z B'))

/-- The bilinear form of the Hessian of `Σ_X E_X` at `U`. -/
@[expose] def phiE (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : ℝ :=
  ∑ X, d2 (d.E X) X U (rX X B) (rX X B')

/-- The bilinear form of the Hessian of `S` at `U`. -/
@[expose] def phiS (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : ℝ :=
  α * phiW d.W U B B' + phiE d U B B'

theorem norm_rX_thz_le (X : Finset (Link ℤ)) (z : Pt (Torus L)) (B : Field (Torus L) (Lie N)) :
    ‖rX X (thz z B)‖ ≤ ‖B‖ :=
  norm_rX_le X _ (norm_nonneg _) fun _ => norm_le_pi_norm B _

theorem summable_d2W (W : LocalTerms N c Cj) (z : Pt (Torus L)) (V : Field ℤ (SU N))
    (B B' : Field (Torus L) (Lie N)) :
    Summable fun X => d2 (W.a X) X V (rX X (thz z B)) (rX X (thz z B')) := by
  refine Summable.of_norm_bounded (summable_cNorm2 W (‖B‖ * ‖B'‖)) fun X => ?_
  rw [Real.norm_eq_abs]
  refine (abs_d2_le _ _ _ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (YMFlow.Lib.SUChart.norm_derivX_le_toReal _ _ _ le_rfl
    (YMFlow.Lib.Torus.cNorm_ne_top W 2 X))
    (mul_le_mul (norm_rX_thz_le X z B) (norm_rX_thz_le X z B') (norm_nonneg _) (norm_nonneg _))
    (by positivity) ENNReal.toReal_nonneg

theorem phiW_add_left (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N))
    (B B' B'' : Field (Torus L) (Lie N)) :
    phiW W U (B + B') B'' = phiW W U B B'' + phiW W U B' B'' := by
  unfold phiW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (summable_d2W W z _ B B'').tsum_add (summable_d2W W z _ B' B'')]
  exact tsum_congr fun X => d2_add_left _ _ _ _ _ _

theorem phiW_smul_left (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (r : ℝ)
    (B B' : Field (Torus L) (Lie N)) : phiW W U (r • B) B' = r * phiW W U B B' := by
  unfold phiW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun X => d2_smul_left _ _ _ _ _ _

theorem phiW_symm (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (B B' : Field (Torus L) (Lie N)) :
    phiW W U B B' = phiW W U B' B := by
  unfold phiW
  refine Finset.sum_congr rfl fun z _ => tsum_congr fun X => d2_symm ?_ _ _
  exact (W.smooth X _).of_le (by simpa using YMFlow.Lib.Taylor.le_smooth 2)

theorem phiE_add_left (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' B'' : Field (Torus L) (Lie N)) :
    phiE d U (B + B') B'' = phiE d U B B'' + phiE d U B' B'' := by
  unfold phiE
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => d2_add_left _ _ _ _ _ _

theorem phiE_smul_left (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) (r : ℝ)
    (B B' : Field (Torus L) (Lie N)) : phiE d U (r • B) B' = r * phiE d U B B' := by
  unfold phiE
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ => d2_smul_left _ _ _ _ _ _

theorem phiE_symm (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : phiE d U B B' = phiE d U B' B := by
  unfold phiE
  exact Finset.sum_congr rfl fun X _ => d2_symm (contDiffAt_E_chart d X U) _ _

theorem phiS_add_left (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' B'' : Field (Torus L) (Lie N)) :
    phiS d U (B + B') B'' = phiS d U B B'' + phiS d U B' B'' := by
  unfold phiS
  rw [phiW_add_left, phiE_add_left]
  ring

theorem phiS_smul_left (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) (r : ℝ)
    (B B' : Field (Torus L) (Lie N)) : phiS d U (r • B) B' = r * phiS d U B B' := by
  unfold phiS
  rw [phiW_smul_left, phiE_smul_left]
  ring

theorem phiS_symm (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : phiS d U B B' = phiS d U B' B := by
  unfold phiS
  rw [phiW_symm, phiE_symm]

/-- `phiS d U` as a bilinear map. -/
@[expose] def phiSL (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N)) :
    Field (Torus L) (Lie N) →ₗ[ℝ] Field (Torus L) (Lie N) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (phiS d U) (phiS_add_left d U) (phiS_smul_left d U)
    (fun B B' B'' => by rw [phiS_symm, phiS_add_left, phiS_symm d U B', phiS_symm d U B''])
    (fun r B B' => by rw [phiS_symm, phiS_smul_left, phiS_symm]; rfl)

theorem phiSL_apply (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : phiSL d U B B' = phiS d U B B' := rfl

/-- The polarised Hessian of `S` at `U` is `phiS d U`. -/
theorem bilinOf_vHess_Sd (d : AdmissibleData N c C Cj L α H) (U : Field (Torus L) (SU N))
    (B B' : Field (Torus L) (Lie N)) : bilinOf (vHess (Sd d) U) B B' = phiS d U B B' := by
  have hq : ∀ B₀, vHess (Sd d) U B₀ = phiS d U B₀ B₀ := fun B₀ => vHess_Sd d U B₀
  unfold bilinOf
  rw [hq, hq, hq, phiS_add_left, ← phiSL_apply, ← phiSL_apply, ← phiSL_apply, ← phiSL_apply,
    ← phiSL_apply, map_add, map_add, phiSL_apply, phiSL_apply, phiSL_apply, phiSL_apply,
    phiS_symm d U B' B]
  ring

end Phi

end YMFlow.M456.Proofs.LocalMatrix
