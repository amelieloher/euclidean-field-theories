module

public import YMFlow.M2.Proofs.ScalingAll.Step1
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus08

/-!
# One step: `J_n^*K_n = K_{n+1} - K_{n+1}²` (the statement)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix MeasureTheory

/-- **One step** for one kernel `K` of the class with `K' = K.prime` and `J = J[K]`. -/
theorem step_pk_gen {p : BlockParams} (hb : Odd p.b) {K K' J : Kern} {c C : ℝ} (hc : 0 < c)
    (hBJ : M2.LiftAll.BodyOf p c C K K' J 1) {c1 ν1 C1 c2 ν2 C2 : ℝ}
    {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBK : M2.KmAll.Body c1 ν1 C1 K G)
    (hBK' : M2.KmAll.Body c2 ν2 C2 K' G') {L : ℕ} (hcov : CovBy L J)
    (hcs : ∀ u ∈ kbox, u ≠ 0 →
      K'.transInv u = piK u * (1 + conjSymbol p.b p.r 1 K.transInv u) * piK u)
    {ν : ℝ} (hν : 0 ≤ ν) (hKw : K.wnorm ν ≠ ⊤) (hK'w : K'.wnorm ν ≠ ⊤) :
    pk J K = K' - K'.comp K' := by
  have hb1 : 1 ≤ p.b := hb.pos
  have hJr := body_rowB hb1 hc hBJ
  have hJc := body_colB hb1 hc hBJ
  have hKr := wnorm_rowB hν hKw
  have hKc := wnorm_colB hν hKw
  have hK'r := wnorm_rowB hν hK'w
  have hK'c := wnorm_colB hν hK'w
  have hKT : K.TransInv := hBK.2.1.2.1
  have hK'T : K'.TransInv := hBK'.2.1.2.1
  have hPr := pk_rowB hJr hJc hKr
  have hQr := (YMFlow.M2.Proofs.ScalingAll.RowB.sub hK'r) (hK'r.comp hK'r)
  have hXr := (YMFlow.M2.Proofs.ScalingAll.RowB.sub hPr) hQr
  have hXT : (pk J K - (K' - K'.comp K')).TransInv :=
    Lib.Misc.transInv_sub_KmAll (pk_transInv hcov hKT) (Lib.Misc.transInv_sub_KmAll hK'T (comp_transInv hK'T hK'T))
  have hXc := (YMFlow.M2.Proofs.ScalingAll.ColB.sub (pk_colB hJr hJc hKc)) ((YMFlow.M2.Proofs.ScalingAll.ColB.sub hK'c) ((YMFlow.M2.Proofs.ScalingAll.ColB.comp hK'c) hK'c))
  refine sub_eq_zero.1 (kern_eq_zero hXT hXc fun q => ?_)
  ext i i'
  have hsym : ∀ q, (pk J K - (K' - K'.comp K')).symbolK q =
      (pk J K).symbolK q - (K'.symbolK q - K'.symbolK q * K'.symbolK q) := fun q => by
    rw [(@Lib.Torus.symbolK_sub _ _ (rowB_origin hPr) (rowB_origin hQr)), (@Lib.Torus.symbolK_sub _ _ (rowB_origin hK'r))
      (rowB_origin (hK'r.comp hK'r)), symbol_comp hK'T hK'T hK'r hK'c]
  have hae := (symbol_pk hb hc hBK hBJ hKT hKc (fun e => (hKr e).1) (fun q _ => body_proj hBK q) i i'
    (rowB_origin hPr i i')).1
  have hzero : ∀ᵐ u ∂μk, ‖(pk J K - (K' - K'.comp K')).symbolK u i i'‖ ≤ 0 := by
    filter_upwards [hae, ae_kbox, ae_hvec_ne'] with u h1 hu hv
    have h0 : u ≠ 0 := fun h => hv (by subst h; funext a; simp [hvec])
    rw [hsym, Matrix.sub_apply, h1, Mfun_def]
    have hcong : conjSymbol p.b p.r 1 (fun q => (K.transInv q)ᴴ * K.symbolK q * K.transInv q) u =
        conjSymbol p.b p.r 1 K.transInv u := by
      refine Lib.Haar.conjSymbol_congr p.b p.r 1 _ _ u fun z hz => ?_
      rw [Lib.Haar.fineMom_eq]
      have hpos : (0 : ℝ) < ((p.b ^ 1 : ℕ) : ℝ) := by exact_mod_cast pow_pos hb.pos 1
      exact body_CKC hBK (Lib.Haar.fineMom_mem_kbox (hb.pow) hz hu) (fm_ne_zero hpos hu h0 z)
    rw [hcong, step_algebra (body_herm hBK' u) (piK_idem hv) (body_proj hBK' u) (hcs u hu h0)
      (body_KCK hBK' hu h0)]
    simp
  have hall := le_of_ae (S := fun u => ‖(pk J K - (K' - K'.comp K')).symbolK u i i'‖) (B := fun _ => 0)
    (Lib.Torus.continuous_symbolK_entry hXr i i').norm continuous_const
    (fun u z => by simp only [Lib.Torus.symbolK_shift]) (fun _ _ => rfl) hzero q
  exact norm_le_zero_iff.1 hall

end YMFlow.M2.Proofs.ScalingAll
