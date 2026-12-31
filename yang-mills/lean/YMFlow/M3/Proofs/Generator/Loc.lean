module

public import YMFlow.M3.Proofs.Generator.Ker
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Ward.XQ1

/-!
# l.generator, helper: `𝒦` and `𝒟` are local

On the links and points of `ℤ⁴` in their own units and, for the flux `b⁻²t`, in coarse units.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward
open scoped Topology

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem ll_Dker (X : Lie N) : LL (wS linkSites) (wS ptSites) (tl (Dker0 X).lab) := by
  obtain ⟨H⟩ := YMFlow.Lib.SUChart.haarChart_nonempty N
  have g := gaugeV_one H X
  have gt := gaugeT_one H X
  have e : tl (Dker0 X).lab = fun k φ => tT (vD0 (vL X) k φ) := by
    funext k φ
    exact (dV_one X ![] k φ).trans (congrArg tT (funext fun t => g.dD0 k φ t))
  rw [e]
  have h : C2 X linkSites ptSites fun k φ => tT (vD0 (vL X) k φ) := fun u s x r β => by
    refine (congrArg tT (funext fun t => (gaugeC_one H X).r0 u s x r β t)).trans ?_
    exact tT_ph (fun _ => cd_ph (fun _ => gt.c0 _ _) _ _ _ _) (fun _ => tT_ph (fun _ => gt.c0 _ _) (fun _ => rfl) _ _ _ _) _ _ _ _
  refine ll_of_dec (h.dec sok_link YMFlow.Lib.Ward.cel_link sok_pt fun i K => ?_) (fun _ _ => one_le_dd _ _)
    (wS_one_le _) (wS_one_le _) (fun _ _ => w_le_dd _ _) fun _ _ => by rw [dd_comm]; exact w_le_dd _ _
  refine YMFlow.Lib.Taylor.bdd_of_fin _ (s := ({i.1.1, i.1.tgt} : Set (Pt ℤ)) ×ˢ Set.univ) ?_ fun φ hφ => ?_
  · exact (Set.toFinite _).prod (Set.finite_univ (α := LieIdx N))
  · have h0 : ∀ n, Dker0 X n i.1 φ.1 = 0 := fun n => YMFlow.Lib.SUChart.Dker0_eq_zero X n i.1
      (fun h => hφ ⟨Or.inl h.symm, trivial⟩) fun h => hφ ⟨Or.inr h.symm, trivial⟩
    have : tT (vD0 (vL X) i φ) = 0 := by
      rw [← congrFun (congrFun e i) φ]
      exact T3.ext fun n => congrFun (congrFun (h0 n) i.2) φ.2
    rw [this, n3_zero, zero_mul]

/-! ## Change of the weights -/

theorem gd_wt {α β : Type} {w w' : α → ℝ} {v v' : β → ℝ} {A : α → β → T3} {C : ℝ} (hw : ∀ a, 0 ≤ w a)
    (hv' : ∀ b, 0 ≤ v' b) (h1 : ∀ a, w a ≤ C * w' a) (h2 : ∀ b, v' b ≤ C * v b) (hC : 0 ≤ C)
    (h : GD w v A) : GD w' v' A := fun K => by
  obtain ⟨m, E, hE, h3⟩ := h K
  refine ⟨m, C ^ K * E * C ^ m, by positivity, fun a b => ?_⟩
  calc n3 (A a b) * v' b ^ K ≤ n3 (A a b) * (C * v b) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv' b) (h2 b) K) (n3_nonneg _)
    _ = C ^ K * (n3 (A a b) * v b ^ K) := by rw [mul_pow]; ring
    _ ≤ C ^ K * (E * w a ^ m) := mul_le_mul_of_nonneg_left (h3 a b) (by positivity)
    _ ≤ C ^ K * (E * (C * w' a) ^ m) := by have := hw a; gcongr; exact h1 a
    _ = _ := by rw [mul_pow]; ring

theorem ll_wt {α β : Type} {w w' : α → ℝ} {v v' : β → ℝ} {A : α → β → T3} {C : ℝ} (hw : ∀ a, 0 ≤ w a)
    (hw' : ∀ a, 0 ≤ w' a) (hv : ∀ b, 0 ≤ v b) (hv' : ∀ b, 0 ≤ v' b) (h1 : ∀ a, w a ≤ C * w' a)
    (h1' : ∀ a, w' a ≤ C * w a) (h2 : ∀ b, v b ≤ C * v' b) (h2' : ∀ b, v' b ≤ C * v b) (hC : 0 ≤ C)
    (h : LL w v A) : LL w' v' A := ⟨gd_wt hw hv' h1 h2' hC h.1, gd_wt hv hw' h2 h1' hC h.2⟩

variable {b : ℕ}

theorem wt_cmp {S : Type} {d d' : SiteData S} (hb : 1 ≤ b) (h : ∀ s, d'.pos s = (b : ℝ)⁻¹ • d.pos s)
    (p : S × LieIdx N) : wS d p ≤ b * wS d' p ∧ wS d' p ≤ b * wS d p := by
  have h0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 := YMFlow.Lib.Misc.enorm4_nonneg (d.pos p.1)
  have e1 : enorm4 (d'.pos p.1) = (b : ℝ)⁻¹ * enorm4 (d.pos p.1) := by
    rw [h]; exact YMFlow.Lib.Misc.enorm4_smul (by positivity) _
  have h2 : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h0
  unfold wS
  rw [e1]
  constructor
  · rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity)]; linarith
  · have h3 : (b : ℝ)⁻¹ * enorm4 (d.pos p.1) ≤ 1 * enorm4 (d.pos p.1) := by gcongr
    have h4 : 1 * (1 + enorm4 (d.pos p.1)) ≤ b * (1 + enorm4 (d.pos p.1)) := by gcongr
    linarith

/-- A local kernel in the units of the fine lattice is local in coarse units. -/
theorem ll_fine {S S' : Type} {d e : SiteData S} {d' e' : SiteData S'} (hb : 1 ≤ b)
    (h : ∀ s, e.pos s = (b : ℝ)⁻¹ • d.pos s) (h' : ∀ s, e'.pos s = (b : ℝ)⁻¹ • d'.pos s) {F : TKer N S S'}
    (hF : LL (wS d) (wS d') (tl F.lab)) : LL (wS e) (wS e') (tl F.lab) :=
  ll_wt (C := b) (fun _ => zero_le_one.trans (wS_one_le _ _)) (fun _ => zero_le_one.trans (wS_one_le _ _))
    (fun _ => zero_le_one.trans (wS_one_le _ _)) (fun _ => zero_le_one.trans (wS_one_le _ _))
    (fun p => (wt_cmp hb h p).1) (fun p => (wt_cmp hb h p).2) (fun p => (wt_cmp hb h' p).1)
    (fun p => (wt_cmp hb h' p).2) (by positivity) hF

end YMFlow.M3.Proofs.Generator
