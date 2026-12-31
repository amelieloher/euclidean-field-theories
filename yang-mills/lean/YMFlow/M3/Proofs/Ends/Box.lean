module

public import YMFlow.M3.Proofs.Ends.RetZ
public import YMFlow.M3.Proofs.Ends.GapOne
public import YMFlow.M3.Proofs.Ends.EnergyFine

/-!
# l.ends, helper: the cell of the fine lattice is `b⁴` cells of one lattice (B:616)

`cs_boxD`, `low_box`: the sums per coarse cell of invariant densities of the fine lattice. `gg_cv_one`: the ghost vertices of one lattice are covariant.
`absConv_fineX`: the sums of one lattice at the flux `b⁻²t` converge absolutely.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)
open YMFlow.Lib.Gaussian (cb fluxScale_apply Dker_fineX)

variable {N : ℕ} {X : Lie N} {b : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-! ## Units -/

omit [DecidableEq I] in
theorem Fd.fine (hb : 0 < b) {c : ℝ} {M : ℕ} {A : ℝ} (hA : 0 ≤ A) {D : (I → FLab N) → T3} (h : Fd linkSites c M A D) :
    Fd (fineLinkSites b) (c * b) M (A * ((b : ℝ) ^ Fintype.card I) ^ M) D := fun g r s => by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have w : wg linkSites g ≤ (b : ℝ) ^ Fintype.card I * wg (fineLinkSites b) g := by
    unfold wg
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun r _ => add_nonneg zero_le_one (enorm4_nonneg _)) fun r _ => wt_fine hb (g r).1
  have w0 : 0 ≤ wg linkSites g := Finset.prod_nonneg fun r _ => add_nonneg zero_le_one (enorm4_nonneg _)
  have e : c * b * enorm4 ((fineLinkSites b).pos (g r).1 - (fineLinkSites b).pos (g s).1) = c * enorm4 (linkSites.pos (g r).1 - linkSites.pos (g s).1) := by
    have : (fineLinkSites b).pos (g r).1 - (fineLinkSites b).pos (g s).1 = (b : ℝ)⁻¹ • (linkSites.pos (g r).1 - linkSites.pos (g s).1) := (smul_sub _ _ _).symm
    rw [this, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    field_simp
  rw [e]
  refine (h g r s).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 w M) hA

/-- **The sum per coarse cell** of a density of one lattice. -/
theorem cs_boxD (hb : 0 < b) (k : I) {D : (I → FLab N) → T3} (hD : Dn linkSites D) :
    cs (cpF b) k D = ((b : ℝ) ^ 4) • cs (fun e : Link ℤ => e.1) k D := by
  obtain ⟨c, hc, M, A, hA, hd⟩ := hD.fd
  have hS := stOk_fine (N := N) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact cs_box hb k hD.inv (hD.sc stOk_link k) (sc_of_fd hS.ok hS.fc hS.cell (mul_pos hc hb') (by positivity) (Fd.fine hb hA hd) k)

/-- **The graphs per coarse cell.** -/
theorem low_box (hb : 0 < b) {V : (Fin 3 → FLab N) → T3} {V' : (Fin 2 ⊕ Fin 2 → FLab N) → T3} {W G : (Fin 2 → FLab N) → T3}
    {ψ : (Fin 3 ⊕ Fin 3 → Link ℤ) → ℝ} (hV : Vx X linkSites V) (hV' : Vx X linkSites V') (hW : Vx X linkSites W) (hG : Tp X linkSites G)
    (hψ : CutOk linkSites ψ) : low (cpF b) V V' W ψ G = ((b : ℝ) ^ 4) • low (fun e : Link ℤ => e.1) V V' W ψ G := by
  have e1 : qd (cpF b) W G = ((b : ℝ) ^ 4) • qd (fun e : Link ℤ => e.1) W G := cs_boxD hb 0 (Dn.of hW hG)
  have e2 : qua (cpF b) V' G G = ((b : ℝ) ^ 4) • qua (fun e : Link ℤ => e.1) V' G G := cs_boxD hb (.inl 0 : Fin 2 ⊕ Fin 2) (Dn.of hV' (hG.mul hG))
  have e3 : cub (cpF b) V ψ ![G, G, G] = ((b : ℝ) ^ 4) • cub (fun e : Link ℤ => e.1) V ψ ![G, G, G] :=
    cs_boxD hb (.inl 0 : Fin 3 ⊕ Fin 3) (cub_dn_cut (L := ![G, G, G]) hV (fun i => by fin_cases i <;> exact hG) hψ)
  unfold low
  rw [e1, e2, e3]
  module

/-! ## The cutoffs -/

theorem chiR_fine (χ : ℝ → ℝ) (hb : 0 < b) (R : ℝ) (x : Dir → ℝ) : chiR χ R ((b : ℝ)⁻¹ • x) = chiR χ (b * R) x := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold chiR esq
  refine congrArg χ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  by_cases hR : R = 0
  · simp [hR]
  · field_simp

theorem psi3_fine (χ : ℝ → ℝ) (hb : 0 < b) (R : ℝ) (s : Fin 3 ⊕ Fin 3 → Link ℤ) :
    psi3 (jointLinkSites b) χ R (fun r => .inl (s r)) = psi3 linkSites χ (b * R) s := by
  unfold psi3
  rw [← chiR_fine χ hb]
  refine congrArg _ ?_
  have e : ∀ u : Fin 3 → Link ℤ, cen (jointLinkSites b) (fun r => .inl (u r)) = (b : ℝ)⁻¹ • cen linkSites u := fun u => by
    unfold cen
    show (1 / 3 : ℝ) • ((b : ℝ)⁻¹ • midpt (u 0) + (b : ℝ)⁻¹ • midpt (u 1) + (b : ℝ)⁻¹ • midpt (u 2)) = (b : ℝ)⁻¹ • (1 / 3 : ℝ) • (midpt (u 0) + midpt (u 1) + midpt (u 2))
    rw [← smul_add, ← smul_add, smul_comm]
  rw [e fun r => s (.inl r), e fun r => s (.inr r), smul_sub]

theorem psi2_fine (χ : ℝ → ℝ) (hb : 0 < b) (R : ℝ) (s : Fin 2 → Link ℤ) :
    psi2 (jointLinkSites b) χ R (fun r => .inl (s r)) = psi2 linkSites χ (b * R) s := by
  unfold psi2
  rw [← chiR_fine χ hb]
  exact congrArg _ (smul_sub _ _ _).symm

/-! ## The ghost vertices of one lattice -/

omit [Fintype I] [DecidableEq I] in
theorem cv_one [Fintype I] [DecidableEq I] {V : (I → JLab N) → T3} (h : Cv X (jointLinkSites 1) V) : Cv X linkSites fun x : I → FLab N => V fun r => Lib.Graphs.jl (x r) := fun u s α => by
  have e1 : ∀ e : Link ℤ, (jointLinkSites 1).shift u (.inl e) = .inl (linkSites.shift u e) := fun e => by
    refine congrArg Sum.inl (Prod.ext ?_ rfl)
    show e.1 + coarseZ 1 u = e.1 + u
    refine congrArg _ (funext fun i => ?_)
    simp [coarseZ]
  have e2 : ∀ e : Link ℤ, (jointLinkSites 1).pos (.inl e) = linkSites.pos e := fun e => by
    show ((1 : ℕ) : ℝ)⁻¹ • midpt e = midpt e
    rw [Nat.cast_one, inv_one, one_smul]
  have := h u (fun r => .inl (s r)) α
  simp only [e1, e2] at this
  exact this

theorem gg_cv_one {Nf : TKer N (Pt ℤ) (Link ℤ)} (hN : Nf.CommMagnetic X ptSites linkSites) :
    Cv X linkSites (gg2 (oD2 X) (tl Nf.lab)) ∧ Cv X linkSites (gg1 (oD1 X) (tl Nf.lab)) := by
  have e1 : fineX 1 X = X := by simp [fineX]
  have hM : (TKer.jrow Nf (0 : TKer N (Pt ℤ) (Link ℤ))).CommMagnetic X (finePtSites 1) (jointLinkSites 1) :=
    mag_jrow (mag_units one_pos (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by rw [e1]; exact fun u _ => hN u trivial)) YMFlow.Lib.Resolvent.sz_cm_zero
  have hk := kN_cv one_pos hM
  have em : mF (tl (TKer.jrow Nf (0 : TKer N (Pt ℤ) (Link ℤ))).lab) = tl (TKer.jrow Nf (0 : TKer N (Pt ℤ) (Link ℤ))).lab := by
    funext φ k
    obtain ⟨e | e, α⟩ := k <;> rfl
  have g := fun x : Fin 2 → FLab N => gg_fine (b := 1) (X := X) (tl (TKer.jrow Nf (0 : TKer N (Pt ℤ) (Link ℤ))).lab) x
  rw [em, e1] at g
  have h2 := cv_one (gg2_cv one_pos hk)
  have h1 := cv_one (gg1_cv one_pos hk)
  rw [funext fun x => (g x).1] at h2
  rw [funext fun x => (g x).2] at h1
  exact ⟨h2, h1⟩

/-! ## Convergence at the flux `b⁻²t` -/

theorem absConv_fineX {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (b : ℕ)
    {G : TKer N (Link ℤ) (Link ℤ)} {Nk : TKer N (Pt ℤ) (Link ℤ)} {ψ : (Dir → ℝ) → ℝ} (h : (oneLattice W0 W1 H X).AbsConv G.labFF Nk.labGF ψ) :
    (oneLattice W0 W1 H (fineX b X)).AbsConv (G.fluxScale b).labFF (Nk.fluxScale b).labGF ψ := by
  have hG : ∀ (n : Fin 3) i j, (G.fluxScale b).labFF n i j = cb b ^ (n : ℕ) * G.labFF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b G n i.1 j.1) i.2) j.2
  have hN : ∀ (n : Fin 3) i j, (Nk.fluxScale b).labGF n i j = cb b ^ (n : ℕ) * Nk.labGF n i j := fun n i j =>
    congrFun (congrFun (fluxScale_apply b Nk n i.1 j.1) i.2) j.2
  have hD : ∀ (l : ℕ) (is : Fin l → FLab N) (k : FLab N) (φ : GLab N) (n : Fin 3),
      (oneLattice W0 W1 H (fineX b X)).dV l is k φ n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).dV l is k φ n := fun l is k φ n => by
    show (Dker (fineX b X) is).entFG k φ n = _
    rw [Dker_fineX]
    exact congrFun (congrFun (fluxScale_apply b (Dker X is) n k.1 φ.1) k.2) φ.2
  have hP : ∀ (l : ℕ) [NeZero l] (is : Fin l → FLab N) (n : Fin 3),
      (oneLattice W0 W1 H (fineX b X)).phiV l is n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).phiV l is n := fun l _ is n => phiVert_fineX W0 b X is n
  have hw : ∀ (l : ℕ) [NeZero l] (is : Fin l → FLab N) (n : Fin 3),
      (oneLattice W0 W1 H (fineX b X)).wV l is n = cb b ^ (n : ℕ) * (oneLattice W0 W1 H X).wV l is n := fun l _ is n => calWVert_fineX W1 H b X is n
  have key : ∀ {P : Type} {f g : P → ℝ} (a : ℝ), (∀ p, g p = a * f p) → (Summable fun p => |f p|) → Summable fun p => |g p| := fun a e hs => by
    simp only [e, abs_mul]
    exact hs.mul_left _
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun n => ⟨key (cb b ^ (n : ℕ)) (fun p => ?_) (h1 n).1, key (cb b ^ (n : ℕ)) (fun p => ?_) (h1 n).2⟩, fun n => ⟨fun i =>
    ⟨key (cb b ^ (n : ℕ)) (fun p => ?_) ((h2 n).1 i).1, key (cb b ^ (n : ℕ)) (fun p => ?_) ((h2 n).1 i).2⟩, key (cb b ^ (n : ℕ)) (fun p => ?_) (h2 n).2.1,
      key (cb b ^ (n : ℕ)) (fun p => ?_) (h2 n).2.2.1, key (cb b ^ (n : ℕ)) (fun p => ?_) (h2 n).2.2.2⟩⟩
  · exact (congrArg (_ * ·) (coefProd_scale (c := cb b) (fun i n => by fin_cases i <;> first | exact hP _ _ _ | exact hG _ _ _) n)).trans (mul_left_comm _ _ _)
  · exact (congrArg (_ * ·) (coefProd_scale (c := cb b) (fun i n => by fin_cases i <;> first | exact hN _ _ _ | exact hD _ _ _ _ _ | exact hG _ _ _) n)).trans
      (mul_left_comm _ _ _)
  all_goals exact coefProd_scale (c := cb b) (fun i n => by fin_cases i <;> first | exact hN _ _ _ | exact hD _ _ _ _ _ | exact hG _ _ _ | exact hP _ _ _ | exact hw _ _ _) n

end YMFlow.M3.Proofs.Ends
