module

public import YMFlow.M3.Proofs.Ends.Step5C
public import YMFlow.M3.Proofs.Ends.SplitErr
public import YMFlow.M3.Proofs.Ends.Func

/-!
# l.ends, helper: the two ends together (B:605-648)

At both ends the matter part of `𝒱_R` is the gapped part, plus the one-lattice graphs of the retained vertices with the line `𝒢_R`, plus an error
`O(R⁻¹(1 + log R)^C)` (`core`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ} {X : Lie N} {V : (Fin 3 → JLab N) → T3} {L : (Fin 2 → JLab N) → T3}
  {V' : (Fin 2 ⊕ Fin 2 → JLab N) → T3} {w γ : (Fin 2 → JLab N) → T3} {p : JLab N → T3} {g : (Fin 2 → JLab N) → T3}
  {ι : Link ℤ → JLink} {dR : SiteData (Link ℤ)} {rT : STyp → Prop} {F : ℝ → TKer N (Link ℤ) (Link ℤ)}

theorem app_symm {S : Type} {L G : (Fin 2 → S × LieIdx N) → T3} (h : ∀ a b, G ![a, b] = G ![b, a]) (a b : S × LieIdx N) :
    app (fun _ => L) G ![a, b] = app (fun _ => L) G ![b, a] := by
  unfold app
  rw [← (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (S × LieIdx N))).tsum_eq]
  refine tsum_congr fun x => ?_
  have e : (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (S × LieIdx N))) x = ![x 1, x 0] := by
    funext r; fin_cases r <;> rfl
  rw [e, Fin.prod_univ_two, Fin.prod_univ_two, h (x 1) (x 0), vec2 x]
  show L ![a, x 1] * L ![b, x 0] * G x = L ![b, x 0] * L ![a, x 1] * G x
  ring

/-- The quartic graph with dressed lines. -/
theorem qua_dress {S : Type} {dS : SiteData S} {cp : S → Pt ℤ} (hS : StOk N dS cp) {W : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {L G : (Fin 2 → S × LieIdx N) → T3}
    (hW : Vx X dS W) (hL : Vx X dS L) (hG : Tp X dS G) :
    qua cp W (app (fun _ => L) G) (app (fun _ => L) G) = qua cp (app (fun _ => tr L) W) G G := by
  have h := cs_dress hS hW hL (hG.mul hG) (.inl 0 : Fin 2 ⊕ Fin 2)
  unfold qua
  rw [← h]
  refine cs_congr fun z _ => congrArg _ ?_
  exact (app_mul (fun i => app_sm hS hL hG.gb i) (fun i => app_sm hS hL hG.gb i) z).symm

/-- **The two ends.** -/
theorem core (T : TwoVertices.Stmt N) (hχ : IsCutoff χ) (h : S5 b X V L ι dR rT F) (hg : GOk X (jointLinkSites b) V V' w γ p g)
    {G : ℝ → (Fin 2 → JLab N) → T3} (hG : ∀ R, 2 ≤ R → Tp X (jointLinkSites b) (G R)) (sG : ∀ R, 2 ≤ R → ∀ a b, G R ![a, b] = G R ![b, a])
    (hGb : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → Gb (jointLinkSites b) K (A * (1 + Real.log R)) (G R))
    (hX : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hv : ∀ R, 2 ≤ R → ∀ e e' α β, T3.mk (fun m => F R m e e' α β) = G R ![(ι e, α), (ι e', β)]) :
    ∃ C : ℝ, ∀ R, 2 ≤ R → |(mat (jCellPt b) V V' w γ p g (psi3 (jointLinkSites b) χ R) (psi2 (jointLinkSites b) χ R) (app (fun _ => L) (G R))) 2 -
      ((gap (jCellPt b) V V' w γ p g) 2 + (low (jCellPt b) (app (fun _ => tr L) V) (app (fun _ => tr L) (F4r V V' g))
        (app (fun _ => tr L) (W2r V V' w γ p g)) (psi3 (jointLinkSites b) χ R) (G R)) 2)| ≤ errR C R := by
  have hS := stOk_joint (N := N) h.hb
  have h5 := step5 T hχ h hG hGb hX hv
  obtain ⟨K, A, hA, hb⟩ := hGb
  obtain ⟨K', C₁, hC₁, ha⟩ := app_gb (I := Fin 2) hS h.hL K
  obtain ⟨B, hB, he⟩ := err_le hS h.hV hg.g2 hg.gg K' 1
  obtain ⟨Cψ, hCψ, hψ⟩ := psi_sub_one N (jointLinkSites b) hχ
  have herr : ∃ C, ∀ R, 2 ≤ R → |(err (jCellPt b) V γ g (psi3 (jointLinkSites b) χ R) (psi2 (jointLinkSites b) χ R) (app (fun _ => L) (G R))) 2| ≤ errR C R := by
    refine ⟨2 + Cψ * (1 + C₁ * A) ^ 2 * B, fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    have hl := Lib.Taylor.one_le_one_add_log hR
    have hl0 : 0 ≤ 1 + Real.log R := by linarith
    have hCA : 0 ≤ C₁ * A := mul_nonneg hC₁ hA
    have g1 := (ha _ (G R) (mul_nonneg hA hl0) (hb R hR)).weak (L := K') (B := (1 + C₁ * A) * (1 + Real.log R)) (by positivity) le_rfl (by nlinarith)
    have k := he _ _ (Cψ * R⁻¹) _ _ (by nlinarith) (by positivity) g1 (hψ R hR0).1 (hψ R hR0).2
    refine (abs_le_n3 _ 2).trans (k.trans ?_)
    have e2 : (1 + Real.log R) ^ 2 ≤ (1 + Real.log R) ^ (2 + Cψ * (1 + C₁ * A) ^ 2 * B) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; nlinarith [show 0 ≤ Cψ * (1 + C₁ * A) ^ 2 * B by positivity])
    unfold errR
    calc _ = Cψ * (1 + C₁ * A) ^ 2 * B * R⁻¹ * (1 + Real.log R) ^ 2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) e2 (by positivity) (by positivity)
  obtain ⟨C₅, h5⟩ := h5
  have h5' : ∃ C, ∀ R, 2 ≤ R → |-(1 / 12) * (cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) (dpsi b χ R))) 2| ≤ errR C R := ⟨max 0 C₅, fun R hR => by
    rw [abs_mul]
    have k := (h5 R hR).trans (errR_mono hR (le_max_left 0 C₅) (le_max_right 0 C₅))
    have : |(-(1 / 12) : ℝ)| ≤ 1 := by norm_num [abs_le]
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans k⟩
  obtain ⟨C, hC⟩ := errR_add herr h5'
  refine ⟨C, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hc := cutOk_psi3 (S := JLink) (dS := jointLinkSites b) hS.ok hχ hR0
  have hr := tp_app hS h.hL (hG R hR)
  have k1 := mat_split hS hg hr (app_symm (sG R hR)) hc (psi2_inv hS.ok R) (psi2_le hχ R)
  have k2 : qd (jCellPt b) (W2r V V' w γ p g) (app (fun _ => L) (G R)) = qd (jCellPt b) (app (fun _ => tr L) (W2r V V' w γ p g)) (G R) :=
    cs_dress hS (W2r_vx hS hg) h.hL (hG R hR) 0
  have k3 := qua_dress hS (F4r_vx hS hg) h.hL (hG R hR)
  have k4 := cub_dress hS h.hV h.hL (hG R hR) hc
  rw [k2, k3, k4] at k1
  refine le_trans (le_of_eq (congrArg abs ?_)) (hC R hR)
  rw [k1]
  unfold low
  have d : cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) fun s => psi3 (jointLinkSites b) χ R (fun r => s (.inl r)) - psi3 (jointLinkSites b) χ R fun r => s (.inr r)) =
    cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) (dpsi b χ R)) := rfl
  rw [d]
  simp only [T3.add_apply, T3.smul_apply]
  ring

end YMFlow.M3.Proofs.Ends
