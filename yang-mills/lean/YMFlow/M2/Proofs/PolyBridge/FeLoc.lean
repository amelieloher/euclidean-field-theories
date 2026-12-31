module

public import YMFlow.M2.Proofs.PolyBridge.Loc
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Poly.PC1
public import YMFlow.Lib.Poly.Poly02
import YMFlow.Lib.Poly.Poly04

/-!
# x.polybridge, helper: the clause `FeLoc`

At fields with `|A|, |B| ≤ ρ` every coordinate is at most `ρ`, so a kernel of degree `a` has value at most
`ρ^a Σ|F|`, and `Σ|F| ≤ e^{-r dist(e)} nrm_{r, dist e} F`. With `f_{[e,α]}` given by the bracket kernels
(`fBracket_poly`) and their derivatives by `∂ f_{[e,α]} = (∂ br)`, the bracket bound gives `F_e ≤ C (1+ρ)^d e^{-ν' r}`.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace YMFlow.M2.Proofs.PolyBridge

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem nrm_rate_zero {X R : Type} [Fintype X] [CommRing R] [CoordAbs R] {pos : X → Pt R} {Ys : Finset (Pt R)}
    (ρ0 : ℕ) {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) : Lib.Poly.nrm pos Ys 0 ρ0 F = ∑ s, |F s| := by
  simp [Lib.Poly.nrm]

theorem opNorm_le_basis (L : Lie N →L[ℝ] Lie N) : ‖L‖ ≤ ∑ β, ‖L (lieBasis N β)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun X => ?_
  conv_lhs => rw [← (lieBasis N).sum_repr' X]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [(lieBasis N).orthonormal.1 β, one_mul]

theorem norm_sum_basis_le (c : LieIdx N → ℝ) : ‖∑ α, c α • lieBasis N α‖ ≤ ∑ α, |c α| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_smul, (lieBasis N).orthonormal.1 α, mul_one, Real.norm_eq_abs]

section Tor

variable {Yset : Finset (Pt (Torus Lf))}

variable {r : ℝ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {C K : ℝ} {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}

theorem sum_tot_bracket_le (hr : 0 ≤ r) (hC : 0 ≤ C) (hΓ : ∀ x y, |Γ x y| ≤ C) (hK0 : 0 ≤ K)
    (hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b', |slotTheta J ϑ a b'| *
      Real.exp (r * (pdist (posAllT b Lc Lf a) (posAllT b Lc Lf b') : ℕ)) ≤ K)
    (hP : P.DegLE d) (e : Link (Torus Lf)) :
    ∑ α, Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset e.1) (MFam.bracket Γ J P e α) d ≤
      ∑ a ∈ range (d + 1), K ^ a * (Lib.Poly.heatC C d * ((d + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)) := by
  unfold Lib.Poly.tot
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (Lib.Poly.sum_nrm_bracket_le (pos := posAllT b Lc Lf) (Ys := Yset) hr Γ J hC hΓ hK0 hK hP a)
  exact Finset.single_le_sum (f := fun x => ∑ α, Lib.Poly.nrm (posAllT b Lc Lf) Yset r
    (posDistTo Yset (posAllT b Lc Lf (Sum.inl x))) (MFam.bracket Γ J P x α a))
    (fun x _ => Finset.sum_nonneg fun _ _ => Lib.Poly.nrm_nonneg _ _ _) (Finset.mem_univ e)

theorem sum_nrm_bracket_succ_le (hr : 0 ≤ r) (hC : 0 ≤ C) (hΓ : ∀ x y, |Γ x y| ≤ C) (hK0 : 0 ≤ K)
    (hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b', |slotTheta J ϑ a b'| *
      Real.exp (r * (pdist (posAllT b Lc Lf a) (posAllT b Lc Lf b') : ℕ)) ≤ K)
    (hP : P.DegLE d) (e : Link (Torus Lf)) (a : ℕ) :
    ∑ α, Lib.Poly.nrm (posAllT b Lc Lf) Yset r (posDistTo Yset e.1) (MFam.bracket Γ J P e α (a + 1)) ≤
      K ^ (a + 1) * (Lib.Poly.heatC C d * ((d + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)) := by
  refine le_trans ?_ (Lib.Poly.sum_nrm_bracket_le (pos := posAllT b Lc Lf) (Ys := Yset) hr Γ J hC hΓ hK0 hK hP (a + 1))
  exact Finset.single_le_sum (f := fun x => ∑ α, Lib.Poly.nrm (posAllT b Lc Lf) Yset r
    (posDistTo Yset (posAllT b Lc Lf (Sum.inl x))) (MFam.bracket Γ J P x α (a + 1)))
    (fun x _ => Finset.sum_nonneg fun _ _ => Lib.Poly.nrm_nonneg _ _ _) (Finset.mem_univ e)

theorem pderiv_brP (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (hP : P.DegLE d) (e e' : Link (Torus Lf)) (β α : LieIdx N) :
    pderiv (Sum.inl e', β) (Lib.Poly.brP Γ J P d e α) = Lib.Gaussian.polyF (MFam.dfine (MFam.bracket Γ J P e α) e' β) d := by
  rw [Lib.Poly.polyF_dfine, Lib.Poly.brP]
  congr 1
  unfold Lib.Gaussian.polyF
  rw [Finset.sum_range_succ _ (d + 1), Lib.Poly.bracket_degLE Γ J hP e α (d + 1) (by omega), Lib.Gaussian.polyK_zero, add_zero]

theorem sum_nrm_dfine_one (hr : 0 ≤ r) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (e' : Link (Torus Lf))
    (ρ0 a : ℕ) :
    ∑ β, Lib.Poly.nrm (posAllT b Lc Lf) Yset 0 (posDistTo Yset e'.1) (MFam.dfine Q e' β a) ≤
      (a + 1) * (Real.exp (-(r * ρ0)) * Lib.Poly.nrm (posAllT b Lc Lf) Yset r ρ0 (Q (a + 1))) := by
  refine (Finset.single_le_sum (f := fun x : Link (Torus Lf) => ∑ β, Lib.Poly.nrm (posAllT b Lc Lf) Yset 0
    (posDistTo Yset (posAllT b Lc Lf (Sum.inl x))) (MFam.dfine Q x β a))
    (fun x _ => Finset.sum_nonneg fun _ _ => Lib.Poly.nrm_nonneg _ _ _) (Finset.mem_univ e')).trans ?_
  refine (Lib.Poly.sum_nrm_dfine_le (pos := posAllT b Lc Lf) (Ys := Yset) 0 Q a).trans ?_
  rw [nrm_rate_zero]
  gcongr
  exact Lib.Poly.sum_abs_le_nrm hr ρ0 _

theorem deriv_brP_le {ρ : ℝ} (hρ : 0 ≤ ρ) {V : Lib.Poly.Sl Lc Lf N → ℝ} (hV : ∀ k, |V k| ≤ ρ) (hr : 0 ≤ r)
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (hP : P.DegLE d) (e e' : Link (Torus Lf)) (ρ0 : ℕ) :
    ∑ β, ∑ α, |eval V (pderiv (Sum.inl e', β) (Lib.Poly.brP Γ J P d e α))| ≤
      (1 + ρ) ^ d * ∑ α, ∑ a ∈ range (d + 1), (a + 1) *
        (Real.exp (-(r * ρ0)) * Lib.Poly.nrm (posAllT b Lc Lf) Yset r ρ0 (MFam.bracket Γ J P e α (a + 1))) := by
  calc ∑ β, ∑ α, |eval V (pderiv (Sum.inl e', β) (Lib.Poly.brP Γ J P d e α))|
      ≤ ∑ β, ∑ α, (1 + ρ) ^ d * (Real.exp (-(0 * ((posDistTo Yset e'.1 : ℕ) : ℝ))) *
          Lib.Poly.tot (posAllT b Lc Lf) Yset 0 (posDistTo Yset e'.1) (MFam.dfine (MFam.bracket Γ J P e α) e' β) d) :=
        Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun α _ => by
          rw [pderiv_brP Γ J hP]; exact Lib.Poly.abs_eval_polyF_tot le_rfl _ _ d hρ hV
    _ = (1 + ρ) ^ d * ∑ α, ∑ a ∈ range (d + 1), ∑ β,
          Lib.Poly.nrm (posAllT b Lc Lf) Yset 0 (posDistTo Yset e'.1) (MFam.dfine (MFam.bracket Γ J P e α) e' β a) := by
        simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, Lib.Poly.tot, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ ≤ _ := by
        gcongr with α _ a _
        exact sum_nrm_dfine_one hr _ e' ρ0 a

theorem fBracket_le {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (hΓd : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    (hP : P.DegLE d) {ρ : ℝ} (hρ : 0 ≤ ρ) (e : Link (Torus Lf)) {A : Field (Torus Lf) (Lie N)}
    {B : Field (Torus Lc) (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) :
    ‖fBracket Γ J (M2.PolyBridge.polyFn P d) e A B‖ ≤ (1 + ρ) ^ d * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
      ((∑ a ∈ range (d + 1), subC c₀ C₀ ^ a * (Lib.Poly.heatC |C₀| d * (d + 1))) *
        Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)) := by
  rw [Lib.Poly.fBracket_poly Γ hΓ hsym J hP e A B]
  refine (norm_sum_basis_le _).trans ?_
  have hK := fun ϑ hϑ a => row_theta_le (b := b) hc₀ hr h hJ (ϑ := ϑ) hϑ a
  calc ∑ α, |eval (Lib.Poly.cW A B) (Lib.Poly.brP Γ J P d e α)|
      ≤ ∑ α, (1 + ρ) ^ d * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
          Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset e.1) (MFam.bracket Γ J P e α) d) :=
        Finset.sum_le_sum fun α _ => Lib.Poly.abs_eval_polyF_tot hr0 _ _ d hρ (Lib.Poly.abs_cW_le hA hB)
    _ = (1 + ρ) ^ d * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
          ∑ α, Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset e.1) (MFam.bracket Γ J P e α) d) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 + ρ) ^ d * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
          ∑ a ∈ range (d + 1), subC c₀ C₀ ^ a * (Lib.Poly.heatC |C₀| d * ((d + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d))) := by
        gcongr
        exact sum_tot_bracket_le hr0 (abs_nonneg C₀) (fun x y => abs_le_of_decay hc₀ _ (hΓd x y))
          (by linarith [one_le_subC c₀ C₀]) hK hP e
    _ = _ := by
        rw [Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun a _ => by ring

theorem fderiv_fBracket_le {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr : r ≤ c₀ / 2) (h : (Lf : ℕ) = b * Lc)
    (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (hΓd : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    (hP : P.DegLE d) {ρ : ℝ} (hρ : 0 ≤ ρ) (e e' : Link (Torus Lf)) {A : Field (Torus Lf) (Lie N)}
    {B : Field (Torus Lc) (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) :
    ‖fderiv ℝ (fun X : Lie N => fBracket Γ J (M2.PolyBridge.polyFn P d) e (A + atLink e' X) B) 0‖ ≤
      (1 + ρ) ^ d * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
      ((∑ a ∈ range (d + 1), ((a : ℝ) + 1) * (subC c₀ C₀ ^ (a + 1) * (Lib.Poly.heatC |C₀| d * (d + 1)))) *
        Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)) := by
  refine (opNorm_le_basis _).trans ?_
  have hf : ∀ β, fderiv ℝ (fun X : Lie N => fBracket Γ J (M2.PolyBridge.polyFn P d) e (A + atLink e' X) B) 0
      (lieBasis N β) = ∑ α, eval (Lib.Poly.cW A B) (pderiv (Sum.inl e', β) (Lib.Poly.brP Γ J P d e α)) • lieBasis N α := by
    intro β
    simp only [Lib.Poly.fBracket_poly Γ hΓ hsym J hP]
    exact Lib.Poly.fderiv_polyVec _ _ A B e' β
  have hK := fun ϑ hϑ a => row_theta_le (b := b) hc₀ hr h hJ (ϑ := ϑ) hϑ a
  calc ∑ β, ‖fderiv ℝ (fun X : Lie N => fBracket Γ J (M2.PolyBridge.polyFn P d) e (A + atLink e' X) B) 0
        (lieBasis N β)‖
      ≤ ∑ β, ∑ α, |eval (Lib.Poly.cW A B) (pderiv (Sum.inl e', β) (Lib.Poly.brP Γ J P d e α))| :=
        Finset.sum_le_sum fun β _ => by rw [hf]; exact norm_sum_basis_le _
    _ ≤ _ := deriv_brP_le (b := b) (Yset := Yset) hρ (Lib.Poly.abs_cW_le hA hB) hr0 Γ J hP e e' (posDistTo Yset e.1)
    _ = (1 + ρ) ^ d * ∑ a ∈ range (d + 1), ((a : ℝ) + 1) * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
          ∑ α, Lib.Poly.nrm (posAllT b Lc Lf) Yset r (posDistTo Yset e.1) (MFam.bracket Γ J P e α (a + 1))) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (1 + ρ) ^ d * ∑ a ∈ range (d + 1), ((a : ℝ) + 1) * (Real.exp (-(r * (posDistTo Yset e.1 : ℝ))) *
          (subC c₀ C₀ ^ (a + 1) * (Lib.Poly.heatC |C₀| d * ((d + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)))) := by
        gcongr with a
        exact sum_nrm_bracket_succ_le hr0 (abs_nonneg C₀) (fun x y => abs_le_of_decay hc₀ _ (hΓd x y))
          (by linarith [one_le_subC c₀ C₀]) hK hP e a
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring

end Tor

theorem feLoc (N : ℕ) : M2.PolyBridge.FeLoc N := by
  intro b ν c₀ C₀ d hν hc₀
  have hK : 0 ≤ subC c₀ C₀ := by linarith [one_le_subC c₀ C₀]
  have hH := Lib.Poly.heatC_nonneg (abs_nonneg C₀) d
  set C1 : ℝ := ∑ a ∈ range (d + 1), subC c₀ C₀ ^ a * (Lib.Poly.heatC |C₀| d * (d + 1)) with hC1d
  set C2 : ℝ := ∑ a ∈ range (d + 1), ((a : ℝ) + 1) * (subC c₀ C₀ ^ (a + 1) * (Lib.Poly.heatC |C₀| d * (d + 1)))
    with hC2d
  have hC1 : 0 ≤ C1 := Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg hK _) (by positivity)
  have hC2 : 0 ≤ C2 := Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg hK _) (by positivity))
  have hν' : 0 < min ν (c₀ / 2) := lt_min hν (by linarith)
  refine ⟨min ν (c₀ / 2), C1 + C2 + 1, hν', by linarith, ?_⟩
  intro Lc Lf Γ J P Yset h hΓ hsym hΓd hJ hP ρ hρ e _
  have hTT := tot_mono_rate (pos := posAllT b Lc Lf) (Ys := Yset) hν'.le (min_le_left ν (c₀ / 2)) 0 P d
  have hT' := Lib.Poly.tot_nonneg (pos := posAllT b Lc Lf) (Ys := Yset) (min ν (c₀ / 2)) 0 P d
  have hE := Real.exp_pos (-(min ν (c₀ / 2) * (posDistTo Yset e.1 : ℝ)))
  have hR : 0 ≤ (1 + ρ) ^ d := by positivity
  rw [polyLocNorm_eq ν P hP, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith) hR) hE.le)]
  unfold FeSup
  refine iSup_le fun e' => iSup_le fun _ => iSup_le fun A => iSup_le fun _ => iSup_le fun B =>
    iSup_le fun hA => iSup_le fun hB => max_le ?_ ?_
  · rw [← enorm_eq_nnnorm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ _ := fBracket_le (Yset := Yset) hc₀ hν'.le (min_le_right _ _) h hΓ hsym hΓd hJ hP hρ e hA hB
      _ ≤ (1 + ρ) ^ d * (Real.exp (-(min ν (c₀ / 2) * (posDistTo Yset e.1 : ℝ))) *
          ((C1 + C2 + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset ν 0 P d)) := by
        gcongr
        linarith
      _ = _ := by ring
  · rw [← enorm_eq_nnnorm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ _ := fderiv_fBracket_le (Yset := Yset) hc₀ hν'.le (min_le_right _ _) h hΓ hsym hΓd hJ hP hρ e e'
          hA hB
      _ ≤ (1 + ρ) ^ d * (Real.exp (-(min ν (c₀ / 2) * (posDistTo Yset e.1 : ℝ))) *
          ((C1 + C2 + 1) * Lib.Poly.tot (posAllT b Lc Lf) Yset ν 0 P d)) := by
        gcongr
        linarith
      _ = _ := by ring

end YMFlow.M2.Proofs.PolyBridge
