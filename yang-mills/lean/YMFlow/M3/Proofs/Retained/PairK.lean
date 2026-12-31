module

public import YMFlow.M3.Proofs.Retained.PairJ
public import YMFlow.M3.Proofs.Retained.Sum1

/-!
# x.retained, stage B10: `(𝒢∘, 𝒟∘⁺)` is a pair on the fine labels

`lp_mk`: from `𝒢∘Π = 𝒢∘`, `𝒢∘(Π(𝒦Π)) = Π`, `𝒦𝒟 = 0`, `𝒟∘⁺𝒟∘ = 1` on the internal functions. `lpJ`: the kernels of the statement.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

section Abstract

variable {α γ : Type} {w : α → ℝ} {z : γ → ℝ}

/-- `𝒢𝒦 = 1 - 𝒟𝒩`. -/
theorem gk_of (hw : IsWt w) (hz : IsWt z) {G K : α → α → T3} {D : α → γ → T3} {M : γ → α → T3} (hG : LL w w G) (hK : LL w w K)
    (hD : LL w z D) (hM : LL z w M) (hGP : mm G (fun a b => J1 a b - mm D M a b) = G)
    (hGK : mm G (mm (fun a b => J1 a b - mm D M a b) (mm K fun a b => J1 a b - mm D M a b)) = fun a b => J1 a b - mm D M a b)
    (hKD : mm K D = fun _ _ => 0) (a b : α) : mm G K a b + mm D M a b = J1 a b := by
  have hDM : LL w w (mm D M) := hD.mm_ll hw hz hw hM
  have hP : LL w w (fun a b => J1 a b - mm D M a b) := by
    have e : (fun a b => J1 a b - mm D M a b) = fun a b => J1 a b + -mm D M a b := by funext a b; exact sub_eq_add_neg _ _
    rw [e]
    exact (J1_ll hw).add hw hw (Lib.Ward.LL.neg hDM)
  have h1 : mm K (fun a b => J1 a b - mm D M a b) = K := by
    have e : (fun a b => J1 a b - mm D M a b) = fun a b => J1 a b + -mm D M a b := by funext a b; exact sub_eq_add_neg _ _
    rw [e, mm_add_right (sm_ll hw hw hw hK (J1_ll hw)) (sm_ll hw hw hw hK (Lib.Ward.LL.neg hDM)), mm_J1, mm_neg_right,
      ← assoc_dlg hw hw hz hw hK hD (hM.gg hz hw), hKD]
    funext a b
    have : mm (fun (_ : α) (_ : γ) => (0 : T3)) M a b = 0 := (tsum_congr fun _ => zero_mul _).trans tsum_zero
    show K a b + -mm (fun (_ : α) (_ : γ) => (0 : T3)) M a b = K a b
    rw [this, neg_zero, add_zero]
  rw [h1, ← assoc_dlg hw hw hw hw hG hP (hK.gg hw hw), hGP] at hGK
  rw [hGK, sub_add_cancel]

end Abstract

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop}

/-- A pair from matrices with all gauge labels. -/
theorem lp_mk (h : Loc v f int) {G : Ff → Ff → T3} {D : Ff → Gp → T3} {M : Gp → Ff → T3} (hG : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G)
    (hM : LL v.wG (fun a => v.wF (f a)) M) (hs : ∀ a b, G a b = G b a) (hD1 : ∀ a φ, int φ → D a φ = v.D (f a) φ)
    (hD0 : ∀ a φ, ¬ int φ → D a φ = 0) (kd : ∀ i φ, mm v.K v.D i φ = 0)
    (hGP : mm G (fun a b => J1 a b - mm D M a b) = G)
    (hGK : mm G (mm (fun a b => J1 a b - mm D M a b) (mm (rF f v.K) fun a b => J1 a b - mm D M a b)) = fun a b => J1 a b - mm D M a b)
    (hMD : ∀ φ ψ, int φ → int ψ → mm M D φ ψ = J1 φ ψ) : LP v f int G fun ψ a => M ψ.1 a := by
  have hw := Lib.Ward.IsWt.comp h.ok.hF h.inj
  have hz := h.ok.hG
  have hDl : LL (fun a => v.wF (f a)) v.wG D := by
    refine ll_mono hw hz (LL.res h.ok.D_ll f id) fun a φ => ?_
    by_cases q : int φ
    · rw [hD1 a φ q]; exact le_rfl
    · rw [hD0 a φ q, n3_zero]; exact n3_nonneg _
  have hKD : mm (rF f v.K) D = fun _ _ => 0 := by
    funext a φ
    by_cases q : int φ
    · have e := congrFun (congrFun (h.rF_rH v.K h.ok.D_supp) a) ⟨φ, q⟩
      refine Eq.trans (tsum_congr fun k => ?_) (e.trans (kd (f a) φ))
      rw [hD1 k φ q]; rfl
    · refine (tsum_congr fun k => ?_).trans tsum_zero
      rw [hD0 k φ q, mul_zero]
  refine ⟨hG, LL.res hM Subtype.val id, hs, fun a b => ?_, ?_⟩
  · rw [← gk_of hw hz hG (LL.res h.ok.K_ll f f) hDl hM hGP hGK hKD a b]
    congr 1
    refine Eq.trans (tsum_congr fun ψ => ?_) (res_sum Subtype.val_injective (u := fun φ => D a φ * M φ b) fun φ hφ => ?_)
    · rw [hD1 a ψ.1 ψ.2]; rfl
    · rw [hD0 a φ fun q => hφ ⟨φ, q⟩ rfl, zero_mul]
  · funext φ ψ
    have e := hMD φ.1 ψ.1 φ.2 ψ.2
    refine Eq.trans (tsum_congr fun k => ?_) (e.trans ?_)
    · rw [hD1 k ψ.1 ψ.2]; rfl
    · classical
      rw [J1_eq, J1_eq]; unfold I3
      by_cases q : φ = ψ
      · rw [if_pos q, if_pos (congrArg Subtype.val q)]
      · rw [if_neg q, if_neg fun r => q (Subtype.ext r)]

end YMFlow.M3.Proofs.Retained
