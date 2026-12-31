module

public import YMFlow.M3.Proofs.Ends.RetW

/-!
# l.ends, helper: the gapped graphs at `ϑ = 1`

The graphs `gap` of the pair `(𝒢∘, 𝒟∘⁺)` on the joint space are `ℱ_∞(𝒢∘,𝒟∘⁺) - ½⟨𝔭,𝒢∘𝔭⟩` of the fine lattice at the fixed coarse field (`gap_plus`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}
  {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} {J : JointData N}

/-- The cell point of a fine link. -/
abbrev cpF (b : ℕ) (e : Link ℤ) : Pt ℤ := jCellPt b (.inl e)

/-- The fine lattice at the fixed coarse field. -/
abbrev fLat (K : Construction N ε) (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) (X : Lie N) := fineLattice K W0 W1.toLocalTerms H X

theorem cellMap_fine : CellMap (cpF K.b) (fLat K W0 W1 H X).cell := by
  have hC := cellMap_joint (N := N) (YMFlow.Lib.Misc.K_b_pos K)
  constructor
  · intro p q h
    have e := hC.inj (a₁ := (.inl (p.1, p.2.1), p.2.2)) (a₂ := (.inl (q.1, q.2.1), q.2.2)) (congrArg Lib.Graphs.jl h)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (Sum.inl_injective e1)
    exact Prod.ext e3 (Prod.ext e4 e2)
  · exact fun p => hC.zero (.inl (p.1, p.2.1), p.2.2)
  · intro i hi
    obtain ⟨⟨c | c, α⟩, hc⟩ := hC.surj (Lib.Graphs.jl i) hi
    · exact ⟨(c.1, c.2, α), fl_inj' hc⟩
    · exact absurd (congrArg (fun z : JLab N => z.1) hc) (by simp [jointCell, Lib.Graphs.jl])

/-! ## The ghosts -/

theorem sD2_fine (x : Fin 2 → FLab N) (k : FLab N) (φ : GLab N) :
    (InCoarseZ K.b φ.1 → sD2 (fLat K W0 W1 H X) x k φ = 0) ∧ (¬InCoarseZ K.b φ.1 → sD2 (fLat K W0 W1 H X) x k φ = oD2 (fineX K.b X) x k φ) :=
  ⟨fun h => T3.ext fun _ => if_pos h, fun h => T3.ext fun _ => if_neg h⟩

theorem sD1_fine (a : FLab N) (k : FLab N) (φ : GLab N) :
    (InCoarseZ K.b φ.1 → sD1 (fLat K W0 W1 H X) a k φ = 0) ∧ (¬InCoarseZ K.b φ.1 → sD1 (fLat K W0 W1 H X) a k φ = oD1 (fineX K.b X) a k φ) :=
  ⟨fun h => T3.ext fun _ => if_pos h, fun h => T3.ext fun _ => if_neg h⟩

variable {M : GLab N → FLab N → T3}

theorem mD2_fine (hM : ∀ φ k, InCoarseZ K.b φ.1 → M φ k = 0) (x : Fin 2 → FLab N) (k : FLab N) (φ : GLab N) :
    M φ k * sD2 (fLat K W0 W1 H X) x k φ = M φ k * oD2 (fineX K.b X) x k φ := by
  by_cases h : InCoarseZ K.b φ.1
  · rw [hM φ k h, zero_mul, zero_mul]
  · rw [(sD2_fine x k φ).2 h]

theorem mD1_fine (hM : ∀ φ k, InCoarseZ K.b φ.1 → M φ k = 0) (a b k l : FLab N) (φ φ' : GLab N) :
    M φ k * sD1 (fLat K W0 W1 H X) a k φ' * (M φ' l * sD1 (fLat K W0 W1 H X) b l φ) =
      M φ k * oD1 (fineX K.b X) a k φ' * (M φ' l * oD1 (fineX K.b X) b l φ) := by
  by_cases h : InCoarseZ K.b φ.1
  · rw [hM φ k h]; simp only [zero_mul]
  · by_cases h' : InCoarseZ K.b φ'.1
    · rw [hM φ' l h']; simp only [zero_mul, mul_zero]
    · rw [(sD1_fine b l φ).2 h, (sD1_fine a k φ').2 h']

theorem ghSm_fine (hM : ∀ φ k, InCoarseZ K.b φ.1 → M φ k = 0) : GhSm (sD2 (fLat K W0 W1 H X)) (sD1 (fLat K W0 W1 H X)) M where
  two x := ((ghSm_one (fineX K.b X) M).two x).congr fun p => congrArg n3 (mD2_fine hM x p.2 p.1).symm
  one x := ((ghSm_one (fineX K.b X) M).one x).congr fun p => congrArg n3 (mD1_fine hM (x 0) (x 1) p.2.1 p.2.2.2 p.1 p.2.2.1).symm

theorem nJ_mF : mF (nJ K X J) = nJ K X J := by
  funext φ k
  obtain ⟨e | e, α⟩ := k <;> rfl

theorem gg_nJ (hM : ∀ φ k, InCoarseZ K.b φ.1 → tl (DcircPlus K X J.So).lab φ k = 0) (z : Fin 2 → FLab N) :
    gg2 (jD2 K.b X) (nJ K X J) (lz Sum.inl z) = gg2 (sD2 (fLat K W0 W1 H X)) (tl (DcircPlus K X J.So).lab) z ∧
      gg1 (jD1 K.b X) (nJ K X J) (lz Sum.inl z) = gg1 (sD1 (fLat K W0 W1 H X)) (tl (DcircPlus K X J.So).lab) z := by
  have g := gg_fine (b := K.b) (X := X) (nJ K X J) z
  rw [nJ_mF] at g
  exact ⟨g.1.trans (tsum_congr fun p => (mD2_fine hM z p.2 p.1).symm),
    g.2.trans (tsum_congr fun p => (mD1_fine hM (z 0) (z 1) p.2.1 p.2.2.2 p.1 p.2.2.1).symm)⟩

/-! ## The vertices -/

theorem phV_fl {m : ℕ} [NeZero m] (z : Fin m → FLab N) : phV K X W0 (lz Sum.inl z) = T3.mk (finePhiVert K W0 X z) :=
  T3.ext fun n => (finePhiVert_eq K W0 X z n).symm

theorem spV_fl (z : Fin 3 → FLab N) : phV K X W0 (lz Sum.inl z) = spV (fLat K W0 W1 H X) z := phV_fl z

theorem spQ_fl (z : Fin 2 ⊕ Fin 2 → FLab N) : phQ K X W0 (lz Sum.inl z) = spQ (fLat K W0 W1 H X) z := by
  refine Eq.trans (congrArg (phV K X W0) (funext fun r => ?_)) (phV_fl ![z (.inl 0), z (.inl 1), z (.inr 0), z (.inr 1)])
  fin_cases r <;> rfl

theorem spW_fl (z : Fin 2 → FLab N) : wV K X W1 H (lz Sum.inl z) = spW (fLat K W0 W1 H X) z := congrArg T3.mk (jointWVert_inl K X W1 H z)

theorem gJ_supp (x : Fin 2 → JLab N) (h : gJ J x ≠ 0) : ∃ z, lz Sum.inl z = x := by
  obtain ⟨p, hp⟩ := gJ_ne h
  refine ⟨![p.1, p.2], hp ▸ funext fun r => ?_⟩
  fin_cases r <;> rfl

theorem tad_fl (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (hM : ∀ φ k, InCoarseZ K.b φ.1 → tl (DcircPlus K X J.So).lab φ k = 0)
    (hs : ∀ a b, ln J.Go.lab ![a, b] = ln J.Go.lab ![b, a]) (a : FLab N) :
    pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0) (Lib.Graphs.jl a) = tdp (fLat K W0 W1 H X) J.Go.labFF (DcircPlus K X J.So).labGF a := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vg : Vx X (jointLinkSites K.b) (gJ J) := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  have t := (tad_fold (cp := jCellPt K.b) (stJ K) (phV_vx (X := X) W0 2) vg.tp).1 (Lib.Graphs.jl a)
  have ev : ∀ z : Fin 2 → FLab N, (![Lib.Graphs.jl a, lz Sum.inl z 0, lz Sum.inl z 1] : Fin 3 → JLab N) = lz Sum.inl ![a, z 0, z 1] := fun z => by
    funext r; fin_cases r <;> rfl
  have e1 : ∀ z : Fin 2 → FLab N, phV K X W0 ![Lib.Graphs.jl a, lz Sum.inl z 0, lz Sum.inl z 1] * gJ J (lz Sum.inl z) =
      spV (fLat K W0 W1 H X) ![a, z 0, z 1] * ln J.Go.labFF z := fun z => by
    rw [ev, spV_fl (W1 := W1) (H := H)]; rfl
  have i2 : Function.Injective fun p : GLab N × FLab N => ((p.1, Lib.Graphs.jl p.2) : GLab N × JLab N) := fun p q e =>
    Prod.ext (Prod.ext_iff.1 e).1 (fl_inj' (Prod.ext_iff.1 e).2)
  have e2 : ∀ p : GLab N × FLab N, nJ K X J p.1 (Lib.Graphs.jl p.2) * jD1 K.b X (Lib.Graphs.jl a) (Lib.Graphs.jl p.2) p.1 =
      tl (DcircPlus K X J.So).labGF p.1 p.2 * sD1 (fLat K W0 W1 H X) a p.2 p.1 := fun p => by
    rw [jD1_fl]
    by_cases h : InCoarseZ K.b p.1.1
    · have h0 : nJ K X J p.1 (Lib.Graphs.jl p.2) = 0 := hM p.1 p.2 h
      have h1 : tl (DcircPlus K X J.So).labGF p.1 p.2 = 0 := hM p.1 p.2 h
      rw [h0, h1, zero_mul, zero_mul]
    · rw [(sD1_fine a p.2 p.1).2 h]; rfl
  have s1 : Sm fun z : Fin 2 → FLab N => spV (fLat K W0 W1 H X) ![a, z 0, z 1] * ln J.Go.labFF z :=
    (t.comp_inj (lz_inj Sum.inl_injective)).congr fun z => congrArg n3 (e1 z)
  have s2 : Sm fun p : GLab N × FLab N => tl (DcircPlus K X J.So).labGF p.1 p.2 * sD1 (fLat K W0 W1 H X) a p.2 p.1 :=
    ((gt_sm hb (nJ K X J) (Lib.Graphs.jl a)).comp_inj i2).congr fun p => congrArg n3 (e2 p)
  rw [pG_eq hg, tdp_eq (G := J.Go.labFF) hs a s1 s2, sub_eq_add_neg, ← neg_one_smul ℝ (gt _ _ a)]
  have w : wV K X W1 H ![Lib.Graphs.jl a] = T3.mk ((fLat K W0 W1 H X).wV 1 ![a]) := by
    rw [show (![Lib.Graphs.jl a] : Fin 1 → JLab N) = fun r => Lib.Graphs.jl ((![a] : Fin 1 → FLab N) r) from funext fun r => by fin_cases r; rfl]
    exact congrArg T3.mk (jointWVert_inl K X W1 H ![a])
  have k1 : tad (phV K X W0) (gJ J) (Lib.Graphs.jl a) = tad (spV (fLat K W0 W1 H X)) (ln J.Go.labFF) a :=
    ((lz_inj Sum.inl_injective).tsum_eq fun y hy => gJ_supp y (right_ne_zero_of_mul hy)).symm.trans (tsum_congr e1)
  have k2 : gt (jD1 K.b X) (nJ K X J) (Lib.Graphs.jl a) = gt (sD1 (fLat K W0 W1 H X)) (tl (DcircPlus K X J.So).labGF) a :=
    (i2.tsum_eq fun p hp => by
      obtain ⟨k, hk⟩ := nJ_ne (left_ne_zero_of_mul hp)
      exact ⟨(p.1, k), Prod.ext rfl hk⟩).symm.trans (tsum_congr e2)
  rw [w, k1, k2]

/-! ## The graphs -/

theorem qd_fl {b : ℕ} {W : (Fin 2 → JLab N) → T3} {W' : (Fin 2 → FLab N) → T3} (h : ∀ z, W (lz Sum.inl z) = W' z) :
    qd (jCellPt b) W (gJ J) = qd (cpF b) W' (ln J.Go.labFF) :=
  (cs_ret Sum.inl_injective 0 fun x hx => gJ_supp x (right_ne_zero_of_mul hx)).1.trans
    (cs_congr fun z _ => congrArg (· * ln J.Go.labFF z) (h z))

theorem pai_fine (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) {P : JLab N → T3} {P' : FLab N → T3} (h : ∀ a, P (Lib.Graphs.jl a) = P' a)
    (hP : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => P (x 0)) :
    pai (jCellPt K.b) (gJ J) P P = pai (cpF K.b) (ln J.Go.labFF) P' P' ∧
      Sc (cpF K.b) (0 : Fin 2) fun x : Fin 2 → FLab N => P' (x 0) * ln J.Go.labFF x * P' (x 1) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vg : Vx X (jointLinkSites K.b) (gJ J) := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  have r := cs_ret (cp := jCellPt K.b) (N := N) Sum.inl_injective (0 : Fin 2) (D := fun x : Fin 2 → JLab N => P (x 0) * gJ J x * P (x 1)) fun x hx =>
    gJ_supp x (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have e : (fun z : Fin 2 → FLab N => P (lz Sum.inl z 0) * gJ J (lz Sum.inl z) * P (lz Sum.inl z 1)) = fun z => P' (z 0) * ln J.Go.labFF z * P' (z 1) :=
    funext fun z => congrArg₂ (· * ·) (congrArg (· * ln J.Go.labFF z) (h (z 0))) (h (z 1))
  have r1 := r.1
  have r2 := r.2.1 ((pai_dn hP hP vg).sc (stJ K) 0)
  rw [e] at r1 r2
  exact ⟨r1, r2⟩

theorem pair_fine {G : Fin 3 → FLab N → FLab N → ℝ} {Nk : Fin 3 → GLab N → FLab N → ℝ}
    (hs : Sc (cpF K.b) (0 : Fin 2) fun x : Fin 2 → FLab N => tdp (fLat K W0 W1 H X) G Nk (x 0) * ln G x * tdp (fLat K W0 W1 H X) G Nk (x 1)) (n : Fin 3) :
    (fLat K W0 W1 H X).tadpolePair G Nk n = (pai (cpF K.b) (ln G) (tdp (fLat K W0 W1 H X) G Nk) (tdp (fLat K W0 W1 H X) G Nk)) n := by
  have hC := cellMap_fine (K := K) (X := X) (W0 := W0) (W1 := W1) (H := H)
  refine cs_coef (D := fun x : Fin 2 → FLab N => tdp (fLat K W0 W1 H X) G Nk (x 0) * ln G x * tdp (fLat K W0 W1 H X) G Nk (x 1))
    (fun p : ((Dir → Fin K.b) × Dir × LieIdx N) × FLab N => ![(fLat K W0 W1 H X).cell p.1, p.2]) (fun p q e => ?_) (fun p => hC.zero p.1) (fun g hg _ => ?_) hs fun p => ?_
  · exact Prod.ext (hC.inj (congrFun e 0)) (congrFun e 1)
  · obtain ⟨c, hc⟩ := hC.surj _ hg
    exact ⟨(c, g 1), by show ![(fLat K W0 W1 H X).cell c, g 1] = g; rw [hc]; exact vec2 g⟩
  · rw [T3.coefProd_three]; rfl

/-- **The gapped graphs at `ϑ = 1`.** -/
theorem gap_plus (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0))
    (hM : ∀ φ k, InCoarseZ K.b φ.1 → tl (DcircPlus K X J.So).lab φ k = 0) (hs : ∀ a b, ln J.Go.lab ![a, b] = ln J.Go.lab ![b, a])
    (hA : (fLat K W0 W1 H X).AbsConv J.Go.labFF (DcircPlus K X J.So).labGF fun _ => 1) (n : Fin 3) :
    (gap (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gg1 (jD1 K.b X) (nJ K X J))
      (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J)) n =
      (fLat K W0 W1 H X).functional J.Go.labFF (DcircPlus K X J.So).labGF (fun _ => 1) n -
        1 / 2 * (fLat K W0 W1 H X).tadpolePair J.Go.labFF (DcircPlus K X J.So).labGF n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vg : Vx X (jointLinkSites K.b) (gJ J) := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  have vd := gg2_vx hb (kN_vx hb hg.nm hg.nc hg.ne) (isWt_jointSite hb)
  have hf := (func_cs (Sp := fLat K W0 W1 H X) (dS := linkSites) (cp := cpF K.b) cellMap_fine hA (ghSm_fine hM) hs (ψ' := fun _ => 1) (ψ₂ := fun _ => 1)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl).2 n
  obtain ⟨p1, p2⟩ := pai_fine hg (tad_fl (W0 := W0) (W1 := W1) (H := H) hg hM hs) (pG_vx W0 W1 H hg)
  have q1 : qd (jCellPt K.b) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J) =
      qd (jCellPt K.b) (wV K X W1 H) (gJ J) + (-1 : ℝ) • qd (jCellPt K.b) (gg2 (jD2 K.b X) (nJ K X J)) (gJ J) :=
    (qd_add (stJ K) (wV_vx W1 H 1) (vd.const (-1)) vg.tp).trans (congrArg _ (qd_const (stJ K) vd vg.tp (-1)))
  have q2 : qd (jCellPt K.b) (gg2 (jD2 K.b X) (nJ K X J)) (gJ J) = qd (cpF K.b) (gg2 (sD2 (fLat K W0 W1 H X)) (tl (DcircPlus K X J.So).lab)) (ln J.Go.labFF) :=
    qd_fl fun z => (gg_nJ hM z).1
  have q3 : qd (jCellPt K.b) (gg1 (jD1 K.b X) (nJ K X J)) (gJ J) =
      wqd (cpF K.b) (fun _ => 1) (gg1 (sD1 (fLat K W0 W1 H X)) (tl (DcircPlus K X J.So).lab)) (ln J.Go.labFF) := by
    refine (qd_fl (b := K.b) fun z => (gg_nJ (W0 := W0) (W1 := W1) (H := H) hM z).2).trans (cs_congr fun z _ => ?_)
    rw [one_smul]
  have q4 := fC_ret (cp := jCellPt K.b) Sum.inl_injective (V := phV K X W0) (V' := phQ K X W0) (w := wV K X W1 H) (ψ := fun _ => 1) (G := gJ J) gJ_supp
  have e3 := funext fun z => spV_fl (K := K) (X := X) (W0 := W0) (W1 := W1) (H := H) z
  have e4 := funext fun z => spQ_fl (K := K) (X := X) (W0 := W0) (W1 := W1) (H := H) z
  have e2 := funext fun z => spW_fl (K := K) (X := X) (W0 := W0) (W1 := W1) (H := H) z
  rw [e3, e4, e2] at q4
  have e0 : gap (jCellPt K.b) (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gg1 (jD1 K.b X) (nJ K X J))
      (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J) =
      low (jCellPt K.b) (phV K X W0) (phQ K X W0) (wV K X W1 H) (fun _ => 1) (gJ J) + (-(1 / 2) : ℝ) • qd (jCellPt K.b) (gg2 (jD2 K.b X) (nJ K X J)) (gJ J) +
        (1 / 2 : ℝ) • qd (jCellPt K.b) (gg1 (jD1 K.b X) (nJ K X J)) (gJ J) + (-(1 / 2) : ℝ) • pai (jCellPt K.b) (gJ J)
          (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) := by
    unfold gap low
    rw [q1]
    module
  rw [e0, q4, q2, q3, p1, hf, pair_fine p2 n]
  have key : ∀ (x y : T3), (x + (-(1 / 2) : ℝ) • y) n = x n - 1 / 2 * y n := fun x y => by
    simp only [T3.add_apply, T3.smul_apply]; ring
  exact key _ _

end YMFlow.M3.Proofs.Ends
