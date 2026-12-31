module

public import YMFlow.M3.Proofs.Ends.ConvEnds
public import YMFlow.M3.Proofs.Ends.FineVert
public import YMFlow.M3.Proofs.Ends.GapTree
public import YMFlow.M3.Proofs.Ends.EnergyShift
public import YMFlow.M3.Proofs.Ends.Gapped
public import YMFlow.Lib.Resolvent.RX1

/-!
# l.ends, Step 4 at `ϑ = 1`: `(𝒢∘, 𝒟∘⁺)` is the pair of (e.graphs)

All kernels of the gapped part are local up to exponentially small terms, so the products are associative, and the conditions of
`IsGraphsPair` follow from those of `𝒢∘` (`IsGcirc`), of `(𝒟∘*𝒟∘)⁻¹` (`IsGappedLapInv`) and from `(𝒦_f + Q'*Q')𝒟∘ = 0`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- Exponential decay in the distance, up to a power of the weight of one label, gives a local matrix. -/
theorem ll_of_exp {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {A : S × LieIdx N → S' × LieIdx N → T3} {c C : ℝ} {m : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ p q, n3 (A p q) ≤ C * (1 + enorm4 (dS.pos p.1)) ^ m * Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1)))) :
    LL (wS dS) (wS dS') A := by
  refine ll_of_dist (m := m) fun k => ?_
  obtain ⟨B, hB0, hB⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc k
  refine ⟨C * B, by positivity, fun p q => ?_⟩
  have hd := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1 - dS'.pos q.1)
  have hp := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1)
  have hq := wS_one_le dS' q
  have h1 := hB _ hd
  have e1 : Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1))) * Real.exp (c * enorm4 (dS.pos p.1 - dS'.pos q.1)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc n3 (A p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ k
      ≤ C * (1 + enorm4 (dS.pos p.1)) ^ m * Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1))) *
          (B * Real.exp (c * enorm4 (dS.pos p.1 - dS'.pos q.1))) := mul_le_mul (h p q) h1 (by unfold dd; positivity) (by positivity)
    _ = C * B * wS dS p ^ m * (Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1))) *
          Real.exp (c * enorm4 (dS.pos p.1 - dS'.pos q.1))) := by unfold wS; ring
    _ = C * B * (wS dS p ^ m * 1) := by rw [e1]; ring
    _ ≤ C * B * (wS dS p ^ m * wS dS' q ^ m) := by
        have : 0 ≤ wS dS p := zero_le_one.trans (wS_one_le dS p)
        have := one_le_pow₀ (n := m) hq
        gcongr
    _ = _ := by rw [mul_pow]

/-- A kernel which decays exponentially in transport frames is local. -/
theorem ll_of_expDecay {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (h : F.ExpDecay X dS dS') :
    LL (wS dS) (wS dS') (tl F.lab) := by
  obtain ⟨c, hc, B, hB, hBG⟩ := n3_kernel_le (ι := Unit) (F := fun _ => F) (by
    obtain ⟨C, c, hc, h⟩ := h; exact ⟨C, c, hc, fun _ => h⟩)
  exact ll_of_exp hc hB fun p q => hBG () p.1 q.1 p.2 q.2 _ (.inl rfl)

theorem enorm4_rev (x y : Dir → ℝ) : enorm4 (x - y) = enorm4 (y - x) := by
  rw [← YMFlow.Lib.Taylor.enorm4_neg, neg_sub]

theorem enorm4_smul_inv {b : ℕ} (hb : 0 < b) (x : Dir → ℝ) :
    enorm4 ((b : ℝ)⁻¹ • x) ≤ enorm4 x ∧ enorm4 x ≤ b * enorm4 ((b : ℝ)⁻¹ • x) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  have e : enorm4 ((b : ℝ)⁻¹ • x) = (b : ℝ)⁻¹ * enorm4 x := YMFlow.Lib.Misc.enorm4_smul (by positivity) x
  rw [e, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact ⟨mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hb1), le_rfl⟩

/-- `𝒦_f + Q'*Q'` is local. -/
theorem ll_KfQ {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (hX : ‖X‖ = 1) :
    LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (KfQ K W0 X).lab) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨c, hc, C, hC, m, h⟩ := (vok_jointPhiVert K X W0 1).dec_unif (sok_jointLink hb) (finCell_jointLink hb)
  refine ll_of_exp (c := c) (m := m) hc hC fun p q => ?_
  have h1 := h () ![.inl p.1, .inl q.1] ![p.2, q.2] 0 1
  have e : (fun r => ((![.inl p.1, .inl q.1] : Fin 2 → JLink) r, (![p.2, q.2] : Fin 2 → LieIdx N) r)) =
      ![(.inl p.1, p.2), (.inl q.1, q.2)] := by funext r; fin_cases r <;> rfl
  have e2 : tl (KfQ K W0 X).lab p q = T3.mk (jointPhiVert K W0 X ![(.inl p.1, p.2), (.inl q.1, q.2)]) :=
    T3.ext fun n => (congrFun (congrFun (jointKker_ff K W0 X hX n p.1 q.1) p.2) q.2).symm
  rw [e2, ← e]
  refine h1.trans (le_of_eq ?_)
  rw [enorm4_rev ((fineLinkSites K.b).pos p.1)]
  rfl

/-- `𝒟_f` is local. -/
theorem ll_Df (X : Lie N) {b : ℕ} (hb : 0 < b) : LL (wS (fineLinkSites b)) (wS (finePtSites b)) (tl (Dker0 (fineX b X)).lab) := by
  obtain ⟨c, hc, C, hC, m, h⟩ := (vok_jointDVert hb X 0).dec_unif (sok_jointSite hb) (finCell_jointSite hb)
  refine ll_of_exp (c := c) (m := m) hc hC fun p q => ?_
  have h1 := h () ![.inl (.inl p.1), .inr q.1] ![p.2, q.2] 0 1
  set is : Fin 0 → JLab N := fun r => Lib.Graphs.jl ((![] : Fin 0 → FLab N) r) with his
  have e : (fun r => ((![.inl (.inl p.1), .inr q.1] : Fin 2 → JSite) r, (![p.2, q.2] : Fin 2 → LieIdx N) r)) =
      (Fin.cons (.inl (.inl p.1), p.2) (Fin.cons (.inr q.1, q.2) fun r => (.inl (is r).1, (is r).2)) : Fin 2 → JSlot N) := by
    funext r; fin_cases r <;> rfl
  have e2 : tl (Dker0 (fineX b X)).lab p q = T3.mk (jointDVert b X (l := 0)
      (Fin.cons (.inl (.inl p.1), p.2) (Fin.cons (.inr q.1, q.2) fun r => (.inl (is r).1, (is r).2)) : Fin 2 → JSlot N)) :=
    T3.ext fun n => ((jointDVert_cons X (.inl p.1) q.1 p.2 q.2 is n).trans
      (congrFun (congrFun (jointDker_inl X b ![] n p.1 q.1) p.2) q.2)).symm
  rw [e2, ← e]
  refine h1.trans (le_of_eq ?_)
  rw [enorm4_rev ((fineLinkSites b).pos p.1)]
  rfl

/-- `𝒟∘` is local. -/
theorem ll_fineD (X : Lie N) {b : ℕ} (hb : 0 < b) : LL (wS (fineLinkSites b)) (wS (finePtSites b)) (tl (fineD b X).lab) := by
  have h := ll_Df X hb
  have hle : ∀ p q, n3 (tl (fineD b X).lab p q) ≤ n3 (tl (Dker0 (fineX b X)).lab p q) := fun p q => by
    by_cases hx : InCoarseZ b q.1
    · have : tl (fineD b X).lab p q = 0 := T3.ext fun n => by
        show fineD b X n p.1 q.1 p.2 q.2 = 0
        simp [fineD, hx]
      rw [this, n3_zero]; exact n3_nonneg _
    · refine le_of_eq (congrArg n3 (T3.ext fun n => ?_))
      show fineD b X n p.1 q.1 p.2 q.2 = _
      simp only [fineD, if_neg hx]; rfl
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨m, C, hC, h1⟩ := h.1 k
    exact ⟨m, C, hC, fun p q => (mul_le_mul_of_nonneg_right (hle p q) (pow_nonneg (zero_le_one.trans (wS_one_le _ q)) k)).trans (h1 p q)⟩
  · obtain ⟨m, C, hC, h1⟩ := h.2 k
    exact ⟨m, C, hC, fun q p => (mul_le_mul_of_nonneg_right (hle p q) (pow_nonneg (zero_le_one.trans (wS_one_le _ p)) k)).trans (h1 q p)⟩

section NNs

variable {S S' S'' : Type} {w : S × LieIdx N → ℝ} {v : S' × LieIdx N → ℝ} {z : S'' × LieIdx N → ℝ}

theorem nn_ll_gg (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {F : TKer N S S'} {G : TKer N S' S''} (hF : LL w v (tl F.lab))
    (hG : GG v z (tl G.lab)) : NN F G := fun p q => nn_vd_vg hv (hF.row hw p) (hG.col hz q)

theorem nn_gg_ll (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {F : TKer N S S'} {G : TKer N S' S''} (hF : GG w v (tl F.lab))
    (hG : LL v z (tl G.lab)) : NN F G := fun p q => nn_vg_vd hv (hF.row hw p) (hG.col hz q)

/-- Associativity of the products of local kernels. -/
theorem ll_assoc {S₃ : Type} {y : S₃ × LieIdx N → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : TKer N S S'}
    {B : TKer N S' S''} {C : TKer N S'' S₃} (hA : LL w v (tl A.lab)) (hB : LL v z (tl B.lab)) (hC : LL z y (tl C.lab)) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  have h1 := nn_ll_gg hw hv hz hA (hB.gg hv hz)
  have h2 := nn_ll_gg hv hz hy hB (hC.gg hz hy)
  have l1 : LL w z (tl (A.mul B).lab) := by rw [h1.mul_lab]; exact hA.mm_ll hw hv hz hB
  have l2 : LL v y (tl (B.mul C).lab) := by rw [h2.mul_lab]; exact hB.mm_ll hv hz hy hC
  refine Lib.Resolvent.ext_lab ?_
  rw [(nn_ll_gg hw hz hy l1 (hC.gg hz hy)).mul_lab, h1.mul_lab, (nn_ll_gg hw hv hy hA (l2.gg hv hy)).mul_lab, h2.mul_lab]
  exact assoc_dlg hw hv hz hy hA hB (hC.gg hz hy)

theorem ll_mul (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : TKer N S S'} {B : TKer N S' S''} (hA : LL w v (tl A.lab))
    (hB : LL v z (tl B.lab)) : LL w z (tl (A.mul B).lab) := by
  rw [(nn_ll_gg hw hv hz hA (hB.gg hv hz)).mul_lab]; exact hA.mm_ll hw hv hz hB

theorem ll_mulSummable (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : TKer N S S'} {B : TKer N S' S''} (hA : LL w v (tl A.lab))
    (hB : LL v z (tl B.lab)) : A.MulSummable B := (nn_ll_gg hw hv hz hA (hB.gg hv hz)).mulSummable

theorem ll_adj {A : TKer N S S'} (hA : LL w v (tl A.lab)) : LL v w (tl A.adj.lab) := hA.tp

theorem ll_one {_ : DecidableEq S} (hw : IsWt w) : LL w w (tl (TKer.one : TKer N S S).lab) := by
  classical
  have e : tl (TKer.one : TKer N S S).lab = I3 := one_lab
  rw [e]
  have h : ∀ (k : ℕ) (p q : S × LieIdx N), n3 (I3 p q : T3) * w q ^ k ≤ n3 1 * w p ^ k := fun k p q => by
    unfold I3
    split_ifs with h
    · subst h; exact le_rfl
    · rw [n3_zero, zero_mul]; exact mul_nonneg (n3_nonneg _) (hw.pow_pos p k).le
  refine ⟨fun k => ⟨k, n3 1, n3_nonneg _, h k⟩, fun k => ⟨k, n3 1, n3_nonneg _, fun p q => ?_⟩⟩
  have e2 : (I3 q p : T3) = I3 p q := by unfold I3; simp only [eq_comm]
  show n3 (I3 q p) * _ ≤ _
  rw [e2]; exact h k p q

theorem ll_sub (hw : IsWt w) (hv : IsWt v) {A B : TKer N S S'} (hA : LL w v (tl A.lab)) (hB : LL w v (tl B.lab)) :
    LL w v (tl (A - B).lab) := by
  have := hA.add hw hv hB.neg
  refine (congrArg (LL w v) (funext fun p => funext fun q => T3.ext fun n => ?_)).mp this
  exact (sub_eq_add_neg _ _).symm

end NNs

section Algebra

variable {S S' S'' : Type}

/-- The products of local kernels are additive. -/
theorem mul_sub_ll {w : S × LieIdx N → ℝ} {v : S' × LieIdx N → ℝ} {z : S'' × LieIdx N → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z)
    {F : TKer N S S'} {G G' : TKer N S' S''} (hF : LL w v (tl F.lab)) (hG : LL v z (tl G.lab)) (hG' : LL v z (tl G'.lab)) :
    F.mul (G - G') = F.mul G - F.mul G' := by
  have h := YMFlow.Lib.Resolvent.mul_addF (ll_mulSummable hw hv hz hF (ll_sub hv hz hG hG')) (ll_mulSummable hw hv hz hF hG')
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem sub_mul_ll {w : S × LieIdx N → ℝ} {v : S' × LieIdx N → ℝ} {z : S'' × LieIdx N → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z)
    {F F' : TKer N S S'} {G : TKer N S' S''} (hF : LL w v (tl F.lab)) (hF' : LL w v (tl F'.lab)) (hG : LL v z (tl G.lab)) :
    (F - F').mul G = F.mul G - F'.mul G := by
  refine Lib.Resolvent.ext_lab ?_
  have h1 := (nn_ll_gg hw hv hz (ll_sub hw hv hF hF') (hG.gg hv hz)).mul_lab
  have h2 := (nn_ll_gg hw hv hz hF (hG.gg hv hz)).mul_lab
  have h3 := (nn_ll_gg hw hv hz hF' (hG.gg hv hz)).mul_lab
  rw [h1]
  refine (mm_sub_left (A := tl F.lab) (B := tl F'.lab) (fun a c => Sm.of_le (nn_ll_gg hw hv hz hF (hG.gg hv hz) a c) fun _ => n3_mul_le _ _)
    (fun a c => Sm.of_le (nn_ll_gg hw hv hz hF' (hG.gg hv hz) a c) fun _ => n3_mul_le _ _)).trans ?_
  rw [← h2, ← h3]
  rfl

theorem mul_one_ll {_ : DecidableEq S'} {w : S × LieIdx N → ℝ} {v : S' × LieIdx N → ℝ} (hw : IsWt w) (hv : IsWt v)
    {F : TKer N S S'} (hF : LL w v (tl F.lab)) : F.mul TKer.one = F := by
  classical
  refine Lib.Resolvent.ext_lab ?_
  rw [(nn_ll_gg hw hv hv hF ((ll_one hv).gg hv hv)).mul_lab, one_lab, mm_one_right]

theorem one_mul_ll {_ : DecidableEq S} {w : S × LieIdx N → ℝ} {v : S' × LieIdx N → ℝ} (hw : IsWt w) (hv : IsWt v)
    {F : TKer N S S'} (hF : LL w v (tl F.lab)) : TKer.one.mul F = F := by
  classical
  refine Lib.Resolvent.ext_lab ?_
  rw [(nn_ll_gg hw hw hv (ll_one hw) (hF.gg hw hv)).mul_lab, one_lab, mm_one_left]

end Algebra

section Pair

variable {c₀ : ℝ} {Cj₀ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}

theorem intOne_mul_adj (b : ℕ) (X : Lie N) : (intOne b).mul (fineD b X).adj = (fineD b X).adj := by
  classical
  funext n x e
  have hU : ∀ (a c : Fin 3) (u : Pt ℤ), u ∉ ({x} : Finset (Pt ℤ)) → intOne (N := N) b a x u * (fineD b X).adj c u e = 0 := fun a c u hu => by
    have : x ≠ u := fun h => hu (by simp [h])
    simp [intOne, this]
  rw [YMFlow.Lib.Resolvent.mul_fin {x} hU]
  simp only [Finset.sum_singleton]
  by_cases hx : InCoarseZ b x
  · have e1 : ∀ c, (fineD b X).adj c x e = 0 := fun c => by simp [TKer.adj, fineD, hx]
    simp [e1]
  · have e1 : ∀ a : Fin 3, intOne (N := N) b a x x = if a = 0 then 1 else 0 := fun a => by simp [intOne, hx]
    simp only [e1]
    fin_cases n <;> simp [Fin.sum_univ_three]

/-- Polynomial growth from the bound of the matrix, for larger positions. -/
theorem polyGrowth_of_gg {S S' : Type} {dS dT : SiteData S} {dS' dT' : SiteData S'} {F : TKer N S S'}
    (h : GG (wS dS) (wS dS') (tl F.lab)) (h1 : ∀ s, enorm4 (dS.pos s) ≤ enorm4 (dT.pos s))
    (h2 : ∀ s, enorm4 (dS'.pos s) ≤ enorm4 (dT'.pos s)) : F.PolyGrowth dT dT' := by
  obtain ⟨m, C, hC, h⟩ := h
  refine ⟨max C (2 * m : ℕ), fun n s s' α β => ?_⟩
  have a0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
  have b0 := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')
  have a1 := h1 s
  have b1 := h2 s'
  set Z := 1 + enorm4 (dT.pos s) + enorm4 (dT'.pos s') with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith
  calc |F n s s' α β| ≤ n3 (tl F.lab (s, α) (s', β)) := abs_le_n3 (tl F.lab (s, α) (s', β)) n
    _ ≤ C * (wS dS (s, α) ^ m * wS dS' (s', β) ^ m) := h _ _
    _ ≤ C * (Z ^ m * Z ^ m) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ ?_ ?_ m) (pow_le_pow_left₀ ?_ ?_ m) ?_ ?_) hC <;>
          first
          | positivity
          | (unfold wS; positivity)
          | (unfold wS; linarith)
    _ = C * Z ^ ((2 * m : ℕ) : ℝ) := by rw [Real.rpow_natCast, two_mul, pow_add]
    _ ≤ max C (2 * m : ℕ) * Z ^ (max C (2 * m : ℕ)) :=
        mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hZ1 (le_max_right _ _)) (by positivity) (hC.trans (le_max_left _ _))

/-- **`(𝒢∘, 𝒟∘⁺)` is the pair of (e.graphs)** on the fine lattice at the fixed coarse field. -/
theorem graphsPair_gapped (hX : ‖X‖ = 1) (hKD : (KfQ K W0 X).mul (fineD K.b X) = 0) {So : TKer N (Pt ℤ) (Pt ℤ)}
    {Go : TKer N (Link ℤ) (Link ℤ)} (hS : IsGappedLapInv K X So) (hG : IsGcirc K W0 X So Go) :
    IsGraphsPair K W0 X Go (DcircPlus K X So) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have wL := YMFlow.Lib.Resolvent.isWt_fineLink (N := N) hb
  have wP := YMFlow.Lib.Resolvent.isWt_finePt (N := N) hb
  obtain ⟨hS0, hSe, -, -, hSL, hLS⟩ := hS
  obtain ⟨hGs, hGe, -, -, -, hPG, hGP, hGK⟩ := hG
  set D := fineD K.b X with hDdef
  set Np := DcircPlus K X So with hNp
  set Kf := KfQ K W0 X with hKf
  have lD : LL (wS (fineLinkSites K.b)) (wS (finePtSites K.b)) (tl D.lab) := ll_fineD X hb
  have lS := ll_of_expDecay hSe
  have lG := ll_of_expDecay hGe
  have lK : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl Kf.lab) := ll_KfQ W0 hX
  have lDa := ll_adj lD
  have lN : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (tl Np.lab) := ll_mul wP wP wL lS lDa
  have lDN := ll_mul wL wP wL lD lN
  have l1 : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (TKer.one : TKer N (Link ℤ) (Link ℤ)).lab) := ll_one wL
  have hPi : PiCirc K X So = TKer.one - D.mul Np := rfl
  have lPi : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (PiCirc K X So).lab) := by
    rw [hPi]; exact ll_sub wL wL l1 lDN
  have hKa : Kf.adj = Kf := funext fun n => funext fun e => funext fun e' => by
    have h1 : Kker W0.toLocalTerms (fineX K.b X) n e e' = (Kker W0.toLocalTerms (fineX K.b X) n e' e).transpose := by
      ext α β
      exact congrArg (fun a : T3 => a n) (k_symm W0.toLocalTerms (fineX K.b X) (e, α) (e', β))
    have h2 := YMFlow.Lib.Resolvent.mul_adj_eq (QprimeKer K X).adj (QprimeKer K X).adj
    have h3 : ((QprimeKer K X).adj.mul (QprimeKer K X)) n e e' = (((QprimeKer K X).adj.mul (QprimeKer K X)) n e' e).transpose :=
      congrFun (congrFun (congrFun h2 n) e) e'
    show (Kker W0.toLocalTerms (fineX K.b X) n e' e + ((QprimeKer K X).adj.mul (QprimeKer K X)) n e' e).transpose = _
    rw [Matrix.transpose_add, ← h1, ← h3]; rfl
  have hDK : D.adj.mul Kf = 0 := by
    have h := YMFlow.Lib.Resolvent.mul_adj_eq Kf D.adj
    rw [hKa] at h
    rw [h]
    show (Kf.mul D).adj = 0
    rw [hKD]
    funext n x e; exact Matrix.transpose_zero
  have hKP : Kf.mul (PiCirc K X So) = Kf := by
    rw [hPi, mul_sub_ll wL wL wL lK l1 lDN, mul_one_ll wL wL lK, ← ll_assoc wL wL wP wL lK lD lN, hKD]
    rw [Lib.Resolvent.zero_mul', sub_zero]
  have hNK : Np.mul Kf = 0 := by
    rw [hNp, DcircPlus, ll_assoc wP wP wL wL lS lDa lK, hDK, Lib.Resolvent.mul_zero']
  have hGKf : Go.mul Kf = PiCirc K X So := by
    have hPK : (PiCirc K X So).mul Kf = Kf := by
      rw [hPi, sub_mul_ll wL wL wL l1 lDN lK, one_mul_ll wL wL lK, ll_assoc wL wP wL wL lD lN lK, hNK, Lib.Resolvent.mul_zero', sub_zero]
    rw [← hGK, Kcirc, hKP, hPK]
  have hDP : D.adj.mul (PiCirc K X So) = 0 := by
    rw [hPi, mul_sub_ll wP wL wL lDa l1 lDN, mul_one_ll wP wL lDa, ← ll_assoc wP wL wP wL lDa lD lN, hNp, DcircPlus,
      ← ll_assoc wP wP wP wL (ll_mul wP wL wP lDa lD) lS lDa, hLS, intOne_mul_adj, sub_self]
  have hDG : D.adj.mul Go = 0 := by rw [← hPG, ← ll_assoc wP wL wL wL lDa lPi lG, hDP, Lib.Resolvent.zero_mul']
  have hND : Np.mul D = intOne K.b := by rw [hNp, DcircPlus, ll_assoc wP wP wL wP lS lDa lD, hSL]
  have hfK : fineKker K W0 X = Kf := funext fun n => funext fun e => funext fun e' => by
    rw [hKf, ← jointKker_ff K W0 X hX n e e']
    funext α β
    show finePhiVert K W0 X ![(e, α), (e', β)] n = jointPhiVert K W0 X ![(.inl e, α), (.inl e', β)] n
    rw [finePhiVert_eq]
    refine congrArg (fun c : Fin 2 → JLab N => jointPhiVert K W0 X c n) (funext fun r => ?_)
    fin_cases r <;> rfl
  refine ⟨hGs, ?_, ?_, fun n x e hx => ?_, ?_, ll_mulSummable wL wP wL lD lN, ll_mulSummable wP wL wP lN lD,
    ll_mulSummable wP wL wL lDa lG, ?_, hND, hDG⟩
  · exact polyGrowth_of_gg (lG.gg wL wL) (fun e => (enorm4_smul_inv hb (midpt e)).1) fun e => (enorm4_smul_inv hb (midpt e)).1
  · exact polyGrowth_of_gg (lN.gg wP wL) (fun x => (enorm4_smul_inv hb (ptR x)).1) fun e => (enorm4_smul_inv hb (midpt e)).1
  · have h0 : ∀ a u, So a x u = 0 := fun a u => hS0 a x u (.inl hx)
    simp [hNp, DcircPlus, TKer.mul, h0]
  · rw [hfK]; exact ll_mulSummable wL wL wL lG lK
  · rw [hfK, hGKf, hPi, sub_add_cancel]

/-- **The gapped part at `ϑ = 1` contributes `a_{∞,2}`** (Step 4, B:614). -/
theorem gapped_end (hFE : FieldEnergyS.Stmt N ε K) (hGr : Graphs.Stmt N ε K) (hJ : Joint.Stmt N ε K)
    (hFM : M2.FieldMaxwell.Stmt N) (hFD : M2.FieldDensity.Stmt N) (hFS : M2.FlowSeries.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q)
    (Fd : M2.PertFlow K q) (hX : ‖X‖ = 1) (H : HaarChart N) {J : JointData N} (hV : J.ValidGap K (Fd.Winf 0) X) :
    2 * ((fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).functional J.Go.labFF (DcircPlus K X J.So).labGF (fun _ => 1) 2 -
      (1 / 2) * (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).tadpolePair J.Go.labFF (DcircPlus K X J.So).labGF 2) =
      Fd.ainf 2 := by
  obtain ⟨G0, hG0⟩ := exists_G0 hJ hq Fd hX
  exact gapped_two hFE hGr hFM hFD hFS hq Fd hX H hG0 (graphsPair_gapped hX
    (funext fun n => funext fun e => funext fun x => gaugeNull hJ hq Fd hX n e x) hV.1 hV.2.1)

end Pair

end YMFlow.M3.Proofs.Ends
