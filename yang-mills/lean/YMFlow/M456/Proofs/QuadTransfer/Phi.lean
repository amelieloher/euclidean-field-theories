module

public import YMFlow.M456.Proofs.QuadTransfer.Fq
public import YMFlow.M456.Proofs.QuadTransfer.WBound
public import YMFlow.M456.Proofs.QuadTransfer.Steps
public import YMFlow.Lib.Haar.PB3
import YMFlow.Lib.LatticeSym.XR1
import YMFlow.Lib.SUChart.XR1

/-!
# l.quadtransfer: the test function `Φ_R`

For an internal link `e` of `Y_R` (13:207-214), `C_e(U) = Σ_s ε_s pr(U^♮(p_s))` over the plaquettes of `rootSteps`,
and `c_{(e,a)} = ⟨C_e, u_a⟩ = Σ_s ε_s F_{p_s, u_a}`. Then `Φ_R = ½ Σ_{x,y} 𝔪(x,y) c_x c_y` over the internal links
of `Y_R` and the basis. Each `c_x` is a word sum (`cfun_eq`) of words with at most `2 #(links of Y_R) + 4` link letters, all
internal links of `Y_R`; so `Φ_R` is smooth and depends only on the internal links of `Y_R`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- `C_e(U) = Σ_s ε_s pr(U^♮(p_s))` (13:211), the root `0`. -/
def cvec (L : ℕ+) (R : ℕ) (e : Link ℤ) (U : Field (Torus L) (SU N)) : Lie N :=
  ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s =>
    (s.2 : ℝ) • skewPart (hol (rootedField (0 : Pt (Torus L)) R U) (plaqAt 0 s.1) :
      Matrix (Fin N) (Fin N) ℂ)).sum

/-- `c_{(e,a)}(U) = ⟨C_e(U), u_a⟩`. -/
def cfun (L : ℕ+) (R : ℕ) (x : Link ℤ × LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  inner ℝ (cvec L R x.1 U) (lieBasis N x.2)

/-- The word sum of `c_x`. -/
def cW (L : ℕ+) (x : Link ℤ × LieIdx N) : List (ℝ × List (Letter (Link (Torus L)) N)) :=
  bigWS (rootSteps (∑ k, (x.1.1 k).natAbs) x.1.1 x.1.2) fun s => smulWS (s.2 : ℝ) (fqW L s.1 (lieBasis N x.2))

/-- `Φ_R(U) = ½ Σ_{x,y} 𝔪(x,y) c_x(U) c_y(U)`, `x, y` internal links of `Y_R` with an element of the basis. -/
def Phi (L : ℕ+) (R : ℕ) (m : LMat N) (U : Field (Torus L) (SU N)) : ℝ :=
  (1 / 2) * ∑ e ∈ boxLinks R, ∑ a, ∑ f ∈ boxLinks R, ∑ b,
    m (e, a) (f, b) * cfun L R (e, a) U * cfun L R (f, b) U

theorem plaqWithin_of_mem {R : ℕ} {e : Link ℤ} (he : InBox R e) {s : Plaq ℤ × ℤ}
    (hs : s ∈ rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2) : PlaqWithin (InCube 0 R) s.1 :=
  rootSteps_plaqWithin _ _ _ he.1 he.2 s hs

/-- **`c_x` is a word sum.** -/
theorem cfun_eq {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (U : Field (Torus L) (SU N)) : cfun L R x U = wsf (cW L x) U := by
  rw [cfun, cvec, Lib.SUChart.inner_list_sum, cW, wsf_bigWS]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [wsf_smulWS, ← fpxi_eq hL (plaqWithin_of_mem hx hs), Fpxi, real_inner_smul_left]

theorem nlkLe_cW {L : ℕ+} {R : ℕ} {x : Link ℤ × LieIdx N} (hx : InBox R x.1) :
    NlkLe (2 * (boxLinks R).card + 4) (cW L x) :=
  nlkLe_bigWS _ fun _ hs => nlkLe_smulWS _ (nlkLe_fqW (plaqWithin_of_mem hx hs) _)

theorem wsIn_cW {L : ℕ+} {R : ℕ} {x : Link ℤ × LieIdx N} (hx : InBox R x.1) :
    WSIn (boxT L R) (cW L x) :=
  wsIn_bigWS _ fun _ hs => wsIn_smulWS _ (wsIn_fqW (plaqWithin_of_mem hx hs) _)

/-- The norm of the basis matrices. -/
def cB (N : ℕ) : ℝ := ∑ b : LieIdx N, ‖(lieBasis N b).mat‖

theorem cB_nonneg (N : ℕ) : 0 ≤ cB N := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_mat_le_cB (a : LieIdx N) : ‖(lieBasis N a).mat‖ ≤ cB N :=
  Finset.single_le_sum (f := fun b : LieIdx N => ‖(lieBasis N b).mat‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ a)

theorem mass_cW_le {L : ℕ+} {R : ℕ} {x : Link ℤ × LieIdx N} (hx : InBox R x.1) :
    mass (cW L x) ≤ 4 * R * ((1 / (N : ℝ)) * cB N) := by
  rw [cW, mass_bigWS]
  have hb : ∀ s ∈ rootSteps (∑ k, (x.1.1 k).natAbs) x.1.1 x.1.2,
      mass (smulWS (s.2 : ℝ) (fqW L s.1 (lieBasis N x.2))) ≤ (1 / (N : ℝ)) * cB N := by
    intro s hs
    rw [mass_smulWS, mass_fqW]
    rcases rootSteps_sign _ _ _ s hs with h | h <;>
    · rw [h]
      simp only [Int.cast_one, Int.cast_neg, abs_neg, abs_one, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_mat_le_cB _) (by positivity)
  have hlen := (Lib.LatticeSym.length_rootSteps_le (∑ k, (x.1.1 k).natAbs) x.1.1 x.1.2).trans (Lib.LatticeSym.sum_natAbs_le hx)
  calc _ ≤ ((rootSteps (∑ k, (x.1.1 k).natAbs) x.1.1 x.1.2).map fun _ => (1 / (N : ℝ)) * cB N).sum :=
        List.sum_le_sum fun s hs => hb s hs
    _ = (rootSteps (∑ k, (x.1.1 k).natAbs) x.1.1 x.1.2).length * ((1 / (N : ℝ)) * cB N) := by
        simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
    _ ≤ 4 * R * ((1 / (N : ℝ)) * cB N) := by
        gcongr
        · exact mul_nonneg (by positivity) (cB_nonneg N)
        · exact_mod_cast hlen

theorem weval_congr {ι : Type} {S : Set ι} {w : List (Letter ι N)} (h : LettersIn S w) {V V' : ι → SU N}
    (hV : ∀ e ∈ S, V e = V' e) : weval w V = weval w V' := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [weval_cons, weval_cons, ih fun e s he => h e s (List.mem_cons_of_mem _ he)]
    congr 1
    cases l with
    | lnk e s =>
      have he := hV e (h e s List.mem_cons_self)
      cases s <;> simp [Letter.val, he]
    | cst M => rfl

theorem wsf_congr {ι : Type} {S : Set ι} {ws : List (ℝ × List (Letter ι N))} (h : WSIn S ws) {V V' : ι → SU N}
    (hV : ∀ e ∈ S, V e = V' e) : wsf ws V = wsf ws V' := by
  unfold wsf
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [wfun, wfun, weval_congr (h p hp) hV]

theorem isSmooth_cfun {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1) :
    HS.IsSmooth (cfun (N := N) L R x) := by
  have : cfun (N := N) L R x = wsf (cW L x) := funext (cfun_eq hL hx)
  rw [this]
  exact isSmooth_wsf _

theorem isSmooth_Phi {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) (m : LMat N) :
    HS.IsSmooth (Phi (N := N) L R m) := by
  unfold Phi
  refine YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_const _) ?_
  refine YMFlow.Lib.Haar.isSmooth_sum _ fun e he => YMFlow.Lib.Haar.isSmooth_sum _ fun a _ =>
    YMFlow.Lib.Haar.isSmooth_sum _ fun f hf => YMFlow.Lib.Haar.isSmooth_sum _ fun b _ => ?_
  exact YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_mul (YMFlow.Lib.Haar.isSmooth_const _)
    (isSmooth_cfun hL (mem_boxLinks.1 he))) (isSmooth_cfun hL (mem_boxLinks.1 hf))

theorem dependsOn_Phi {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) (m : LMat N) :
    DependsOn (Phi (N := N) L R m) (internalLinks (centredCubeT (L := L) R)) := by
  intro U U' hU
  have hc : ∀ x : Link ℤ × LieIdx N, InBox R x.1 → cfun L R x U = cfun L R x U' := fun x hx => by
    rw [cfun_eq hL hx, cfun_eq hL hx]
    exact wsf_congr (wsIn_cW hx) fun e he => hU e (boxT_sub_internal hL he)
  unfold Phi
  refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun b _ => ?_
  rw [hc (e, a) (mem_boxLinks.1 he), hc (f, b) (mem_boxLinks.1 hf)]

/-- A smooth function is `C^∞` in the links of every finite set. -/
theorem isCk_of_isSmooth {L : ℕ+} {F : Field (Torus L) (SU N) → ℝ} (hF : HS.IsSmooth F)
    (X : Finset (Link (Torus L))) : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X := by
  intro U
  let ℓ : (↥X → Lie N) →ₗ[ℝ] (Link (Torus L) → Lie N) :=
    { toFun := fun a => extendZero X a
      map_add' := fun a b => by
        funext e
        simp only [extendZero, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a => by
        funext e
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have hchart : chart F X U = (fun A => F (HS.expMul A U)) ∘ ℓ := by
    funext a
    show F (expMul (extendZero X a) U) = F (HS.expMul (extendZero X a) U)
    congr 1
  have h0 : ℓ 0 = 0 := map_zero ℓ
  rw [hchart]
  have hF0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => F (HS.expMul A U)) (ℓ 0) := by
    rw [h0]; exact hF U
  exact hF0.comp 0 (LinearMap.toContinuousLinearMap ℓ).contDiff.contDiffAt

end YMFlow.M456.Proofs.QuadTransfer
