module

public import YMFlow.M2.Proofs.GraphsTorus.Lin
public import YMFlow.M2.Statements.Heat
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# GraphsTorus: the torus recursion is the periodisation of a recursion on `ℤ⁴`

Part (iv): with x.heatops `PerOps`, the torus trace of a periodic kernel is the periodisation of the trace
with `Γ` plus that with the trace error kernel `perErr`, the torus join and `Sym` of periodic kernels are periodic.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- `Γ` on the fine free links of `ℤ⁴`. -/
abbrev gamF (b : ℕ) (Γ : Link ℤ → Link ℤ → ℝ) : FineZ b → FineZ b → ℝ := fun x y => Γ x.1 y.1

/-- `Γ^Λ` on the free links of the torus. -/
abbrev gamT (b : ℕ) {Lf : ℕ+} (ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ) : FreeT b Lf → FreeT b Lf → ℝ :=
  fun x y => ΓT x.1 y.1

/-- The data of the comparison: x.heatops, the periodisation data and the bounds of `Γ`, `perErr` at the rate `r`. -/
structure Ctx (N b : ℕ) (Lc Lf : ℕ+) (c₀ C₀ r g gE m : ℝ) (Γ J : Link ℤ → Link ℤ → ℝ)
    (ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ) (JT : Link (Torus Lf) → Link (Torus Lc) → ℝ) : Prop where
  hO : HeatOps.Stmt N
  hL : (Lf : ℕ) = b * Lc
  hr : 0 ≤ r
  per : PerData b Lc Lf c₀ C₀ Γ J ΓT JT
  hg0 : 0 ≤ g
  hg : ∀ x y : FineZ b, |gamF b Γ x y| ≤ g
  hgE0 : 0 ≤ gE
  hgE : ∀ x y : FineZ b, |perErr b Lf Γ x y| ≤ gE
  hm0 : 0 ≤ m
  hm : lineNorm (posZ b ∘ Sum.inl) (posZ b ∘ Sum.inl) r (gamF b Γ) ≤ ENNReal.ofReal m

variable {c₀ C₀ r g gE m : ℝ} {Γ J : Link ℤ → Link ℤ → ℝ} {ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ}

theorem Ctx.covInv (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) : CovInv X.hL (gamF b Γ) :=
  covInv_gam X.hL fun v e e' => (X.per.2.2.2.2.1 v e e').1

theorem Ctx.covInvE (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) : CovInv X.hL (perErr b Lf Γ) :=
  covInv_perErr X.hL fun v e e' => (X.per.2.2.2.2.1 v e e').1

theorem good_trace (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {Γ' : FineZ b → FineZ b → ℝ}
    (hΓ' : CovInv X.hL Γ') {g' : ℝ} (hg' : ∀ x y, |Γ' x y| ≤ g') {d : ℕ}
    {F : MKern (FineZ b) (Link ℤ) N (d + 2)} (hF : Good b Lc Lf r F) : Good b Lc Lf r (MKern.trace Γ' F) :=
  ⟨perInv_trace X.hL hΓ' hF.1, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.2)
    (X.hO.1 _ _ _ (posZ b) r g' Γ' d F X.hr hg').1⟩

theorem good_join (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {p p' d : ℕ} (h : p + p' = d)
    {F : MKern (FineZ b) (Link ℤ) N (p + 1)} {G : MKern (FineZ b) (Link ℤ) N (p' + 1)}
    (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) : Good b Lc Lf r (MKern.join (gamF b Γ) h F G) :=
  ⟨perInv_join X.hL X.covInv h hF.1 hG.1, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top X.hm) hF.2) hG.2)
    (X.hO.2.1 _ _ _ (posZ b) r (gamF b Γ) p p' d h F G X.hr).1⟩

theorem good_bilin (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {p p' d : ℕ} (h : p + p' = d)
    {F : MKern (FineZ b) (Link ℤ) N (p + 1)} {G : MKern (FineZ b) (Link ℤ) N (p' + 1)}
    (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) : Good b Lc Lf r (MKern.bilin (gamF b Γ) h F G) := by
  have hj := good_join X h hF hG
  have hs : Good b Lc Lf r (MKern.sym (MKern.join (gamF b Γ) h F G)) :=
    ⟨perInv_sym X.hL hj.1, ne_top_of_le_ne_top hj.2 (X.hO.2.2.2.1 _ _ _ (posZ b) r d _)⟩
  exact good_smul X.hL hs _

theorem perMK_bilin (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {p p' d : ℕ} (h : p + p' = d) (hd : 1 ≤ d)
    {F : MKern (FineZ b) (Link ℤ) N (p + 1)} {G : MKern (FineZ b) (Link ℤ) N (p' + 1)}
    (hF : Good b Lc Lf r F) (hG : Good b Lc Lf r G) :
    MKern.bilin (gamT b ΓT) h (perMK b Lc Lf F) (perMK b Lc Lf G) =
      perMK b Lc Lf (MKern.bilin (gamF b Γ) h F G) := by
  have hops := X.hO.2.2.2.2.2.2.1 b Lc Lf c₀ C₀ r Γ J ΓT JT X.per X.hr
  have hj := good_join X h hF hG
  have e1 := hops.2.1 p p' d h F G hd hF.1 hG.1 hF.2 hG.2
  have e2 := (hops.1 d _ hj.1 hj.2).1
  funext s
  simp only [MKern.bilin]
  rw [e1, ← e2]
  exact (congrFun (perMK_smul (Lc := Lc) (Lf := Lf) _ (MKern.join (gamF b Γ) h F G).sym) s).symm

theorem perMK_lap (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {d : ℕ} (hd : 1 ≤ d)
    {F : MKern (FineZ b) (Link ℤ) N (d + 2)} (hF : Good b Lc Lf r F) :
    MKern.lap (gamT b ΓT) (perMK b Lc Lf F) =
      perMK b Lc Lf (fun u => MKern.lap (gamF b Γ) F u + MKern.lap (perErr b Lf Γ) F u) := by
  have hops := X.hO.2.2.2.2.2.2.1 b Lc Lf c₀ C₀ r Γ J ΓT JT X.per X.hr
  have h1 := good_smul X.hL (good_trace X X.covInv X.hg hF) (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2)
  have h2 := good_smul X.hL (good_trace X X.covInvE X.hgE hF) (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2)
  show MKern.lap (gamT b ΓT) (perMK b Lc Lf F) = perMK b Lc Lf (fun u =>
    ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 * MKern.trace (gamF b Γ) F u +
      ((d : ℝ) + 2) * ((d : ℝ) + 1) / 2 * MKern.trace (perErr b Lf Γ) F u)
  rw [perMK_add X.hO X.hL X.hr h1 h2]
  funext s
  simp only [MKern.lap]
  rw [hops.2.2 d F hd hF.1 hF.2 s, congrFun (perMK_smul _ _) s, congrFun (perMK_smul _ _) s, mul_add]

/-- The summand of the quadratic term on `ℤ⁴`. -/
def quadTermZ (b : ℕ) (Γ : Link ℤ → Link ℤ → ℝ) (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d)
    (j k d : ℕ) (i : Fin j) (a : Fin (k + 1)) (p : Fin (d + 1)) : MKern (FineZ b) (Link ℤ) N d := fun u =>
  if hi : 1 ≤ (i : ℕ) then MKern.bilin (gamF b Γ) (p := p) (p' := d - p) (d := d) (by omega)
    (Wf a i (p + 1)) (Wf (k - a) (j - i) (d - p + 1)) u else 0

/-- The summand of the quadratic term on the torus. -/
def quadTermT (b : ℕ) {Lc Lf : ℕ+} (ΓT : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (UT : ℕ → ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d) (j k d : ℕ) (i : Fin j) (a : Fin (k + 1))
    (p : Fin (d + 1)) : MKern (FreeT b Lf) (Link (Torus Lc)) N d := fun u =>
  if hi : 1 ≤ (i : ℕ) then MKern.bilin (gamT b ΓT) (p := p) (p' := d - p) (d := d) (by omega)
    (UT i a (p + 1)) (UT (j - i) (k - a) (d - p + 1)) u else 0

theorem heatQuad_eqZ (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d) (j k d : ℕ) :
    heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d =
      fun u => ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1), quadTermZ b Γ Wf j k d i a p u := rfl

theorem heatQuad_eqT (UT : ℕ → ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d) (j k d : ℕ) :
    heatQuad (gamT b ΓT) j (fun i _ a => UT a i) k d =
      fun u => ∑ i : Fin j, ∑ a : Fin (k + 1), ∑ p : Fin (d + 1),
        quadTermT b ΓT (fun i a => UT a i) j k d i a p u := rfl

theorem quadTerm_per (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {j k d : ℕ} (hd : 1 ≤ d)
    (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d)
    (UT : ℕ → ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    (hW : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d', 1 ≤ d' →
      Good b Lc Lf r (Wf a i d') ∧ UT a i d' = perMK b Lc Lf (Wf a i d'))
    (i : Fin j) (a : Fin (k + 1)) (p : Fin (d + 1)) :
    Good b Lc Lf r (quadTermZ b Γ Wf j k d i a p) ∧
      perMK b Lc Lf (quadTermZ b Γ Wf j k d i a p) = quadTermT b ΓT (fun i a => UT a i) j k d i a p := by
  by_cases hi : 1 ≤ (i : ℕ)
  · have h1 := hW a (by omega) i hi i.isLt (p + 1) (by omega)
    have h2 := hW (k - a) (by omega) (j - i) (by omega) (by omega) (d - p + 1) (by omega)
    have eZ : quadTermZ b Γ Wf j k d i a p = MKern.bilin (gamF b Γ) (p := p) (p' := d - p) (d := d)
        (by omega) (Wf a i (p + 1)) (Wf (k - a) (j - i) (d - p + 1)) := funext fun u => dif_pos hi
    have eT : quadTermT b ΓT (fun i a => UT a i) j k d i a p = MKern.bilin (gamT b ΓT) (p := p) (p' := d - p)
        (d := d) (by omega) (UT a i (p + 1)) (UT (k - a) (j - i) (d - p + 1)) := funext fun u => dif_pos hi
    rw [eZ, eT, h1.2, h2.2]
    exact ⟨good_bilin X _ h1.1 h2.1, (perMK_bilin X _ hd h1.1 h2.1).symm⟩
  · have eZ : quadTermZ b Γ Wf j k d i a p = 0 := funext fun u => dif_neg hi
    have eT : quadTermT b ΓT (fun i a => UT a i) j k d i a p = 0 := funext fun u => dif_neg hi
    rw [eZ, eT]
    exact ⟨good_zero X.hL, perMK_zero⟩

theorem perMK_quad (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT) {j k d : ℕ} (hd : 1 ≤ d)
    (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d)
    (UT : ℕ → ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d)
    (hW : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d', 1 ≤ d' →
      Good b Lc Lf r (Wf a i d') ∧ UT a i d' = perMK b Lc Lf (Wf a i d')) :
    Good b Lc Lf r (heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d) ∧
      heatQuad (gamT b ΓT) j (fun i _ a => UT a i) k d =
        perMK b Lc Lf (heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d) := by
  have hT := quadTerm_per X hd Wf UT hW
  have g2 : ∀ (i : Fin j) (a : Fin (k + 1)), Good b Lc Lf r
      (fun u => ∑ p : Fin (d + 1), quadTermZ b Γ Wf j k d i a p u) := fun i a =>
    good_sum X.hL _ fun p _ => (hT i a p).1
  have g1 : ∀ (i : Fin j), Good b Lc Lf r
      (fun u => ∑ a : Fin (k + 1), ∑ p : Fin (d + 1), quadTermZ b Γ Wf j k d i a p u) := fun i =>
    good_sum X.hL _ fun a _ => g2 i a
  rw [heatQuad_eqZ, heatQuad_eqT]
  refine ⟨good_sum X.hL _ fun i _ => g1 i, ?_⟩
  rw [perMK_sum X.hO X.hL X.hr _ fun i _ => g1 i]
  funext s
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [perMK_sum X.hO X.hL X.hr _ fun a _ => g2 i a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [perMK_sum X.hO X.hL X.hr _ fun p _ => (hT i a p).1]
  exact Finset.sum_congr rfl fun p _ => (congrFun (hT i a p).2 s).symm

/-- The kernel on `ℤ⁴` whose periodisation is the torus kernel `U^Λ_{j,k+1,d}`. -/
def wNew (b : ℕ) (Lf : ℕ+) (Γ : Link ℤ → Link ℤ → ℝ) (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d)
    (j k d : ℕ) : MKern (FineZ b) (Link ℤ) N d := fun u =>
  ((k : ℝ) + 1)⁻¹ * ((MKern.lap (gamF b Γ) (Wf k j (d + 2)) u + MKern.lap (perErr b Lf Γ) (Wf k j (d + 2)) u) -
    2⁻¹ * heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d u)

theorem step_ident (X : Ctx N b Lc Lf c₀ C₀ r g gE m Γ J ΓT JT)
    {YT : ℕ → (d : ℕ) → MKern (FreeT b Lf) (Link (Torus Lc)) N d}
    (Wf : ℕ → ℕ → (d : ℕ) → MKern (FineZ b) (Link ℤ) N d) {j k d : ℕ} (hd : 1 ≤ d)
    (h0 : Good b Lc Lf r (Wf k j (d + 2)) ∧ heatU (gamT b ΓT) YT j k (d + 2) = perMK b Lc Lf (Wf k j (d + 2)))
    (hW : ∀ a ≤ k, ∀ i, 1 ≤ i → i < j → ∀ d', 1 ≤ d' →
      Good b Lc Lf r (Wf a i d') ∧ heatU (gamT b ΓT) YT i a d' = perMK b Lc Lf (Wf a i d')) :
    Good b Lc Lf r (wNew b Lf Γ Wf j k d) ∧
      heatU (gamT b ΓT) YT j (k + 1) d = perMK b Lc Lf (wNew b Lf Γ Wf j k d) := by
  obtain ⟨hQ, eQ⟩ := perMK_quad X hd Wf (fun a i => heatU (gamT b ΓT) YT i a) hW
  have hL1 : Good b Lc Lf r (fun u => MKern.lap (gamF b Γ) (Wf k j (d + 2)) u +
      MKern.lap (perErr b Lf Γ) (Wf k j (d + 2)) u) := by
    have := good_comb X.hL (good_trace X X.covInv X.hg h0.1) (good_trace X X.covInvE X.hgE h0.1)
      (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2) (((d : ℝ) + 2) * ((d : ℝ) + 1) / 2)
    exact this
  have hQ2 := good_smul X.hL hQ 2⁻¹
  have hS := good_sub X.hL hL1 hQ2
  refine ⟨good_smul X.hL hS _, ?_⟩
  have eQ' : heatQuad (gamT b ΓT) j (fun i _ => heatU (gamT b ΓT) YT i) k d =
      perMK b Lc Lf (heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d) := eQ
  funext s
  rw [Lib.Resolvent.heatU_succ, if_neg (by omega), h0.2, perMK_lap X hd h0.1, eQ']
  show _ = perMK b Lc Lf (fun u => ((k : ℝ) + 1)⁻¹ * (MKern.lap (gamF b Γ) (Wf k j (d + 2)) u +
      MKern.lap (perErr b Lf Γ) (Wf k j (d + 2)) u - 2⁻¹ * heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d u)) s
  rw [congrFun (perMK_smul ((k : ℝ) + 1)⁻¹ (fun u => MKern.lap (gamF b Γ) (Wf k j (d + 2)) u +
      MKern.lap (perErr b Lf Γ) (Wf k j (d + 2)) u - 2⁻¹ * heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d u)) s,
    perMK_sub X.hO X.hL X.hr hL1 hQ2]
  simp only [congrFun (perMK_smul (Lc := Lc) (Lf := Lf) 2⁻¹ (heatQuad (gamF b Γ) j (fun i _ a => Wf a i) k d)) s]

end YMFlow.M2.Proofs.GraphsTorus
