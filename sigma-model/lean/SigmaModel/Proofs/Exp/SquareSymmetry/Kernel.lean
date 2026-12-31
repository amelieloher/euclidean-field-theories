module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Code

/-! Signed covariance of the regular step kernels (L932–L946, L1206–L1208, L1752). -/

@[expose] public section

open scoped Matrix
namespace SigmaModel.ExpSquareSymmetry

open StepSymmetry

def fineRow (g : StepGrid) (h : Code) (r : RowOf Lattice) : RowOf Lattice :=
  (r.1,g.symBond h r.2)

def coarseRow (h : Code) (r : RowOf Lattice) : RowOf Lattice := (r.1,symEdge h r.2)

theorem fineRow_comp (g : StepGrid) (h k : Code) (r : RowOf Lattice) :
    fineRow g h (fineRow g k r) = fineRow g (composeCode h k) r := by
  simp [fineRow, symBond_comp]

theorem coarseRow_comp (h k : Code) (r : RowOf Lattice) :
    coarseRow h (coarseRow k r) = coarseRow (composeCode h k) r := by
  simp [coarseRow, symEdge_comp]

structure RawLaws (g : StepGrid) (O : StepOps Lattice Lattice) (h : Code) : Prop where
  root : ∀ e f, O.root (g.symBond h e) (g.symBond h f) = sign h e * sign h f * O.root e f
  root' : ∀ e f, O.root' (symEdge h e) (symEdge h f) = sign h e * sign h f * O.root' e f
  isoM : ∀ r t, O.isoM (.inl (fineRow g h r)) (coarseRow h t) =
    sign h r.2 * sign h t.2 * O.isoM (.inl r) t
  isoN : ∀ r t, O.isoN (.inl (coarseRow h r)) (coarseRow h t) =
    sign h r.2 * sign h t.2 * O.isoN (.inl r) t
  isoN' : ∀ Y t, O.isoN (.inr (plaquetteEquiv h Y)) (coarseRow h t) =
    faceSign h * sign h t.2 * O.isoN (.inr Y) t

private theorem map_id (x : Lattice) : symMap identityCode x = x := by
  ext i
  simp [identityCode,sym_coord]

private theorem bond_id (e : EdgeOf Lattice) : symEdge identityCode e = e := by
  rw [sym_edge_formula]
  have hr : reversed identityCode e.2 = false := by obtain ⟨x,i⟩ := e; fin_cases i <;> rfl
  have hd : direction identityCode e.2 = e.2 := rfl
  simp [hr,hd,map_id]

private theorem fine_bond_id (g : StepGrid) (e : EdgeOf Lattice) :
    g.symBond identityCode e = e := by
  change ((symEdge identityCode e).1 + centreShift g identityCode, (symEdge identityCode e).2) = _
  have hs : centreShift g identityCode = 0 := by
    ext i
    simp [centreShift,map_id]
  rw [bond_id, hs, add_zero]

private theorem face_id (Y : Lattice) : plaquetteEquiv identityCode Y = Y := by
  change symMap identityCode Y + plaquetteShift identityCode = _
  rw [map_id]
  have hz : plaquetteShift identityCode = 0 := by ext i; fin_cases i <;> rfl
  rw [hz,add_zero]

theorem RawLaws.id (g : StepGrid) (O : StepOps Lattice Lattice) : RawLaws g O identityCode := by
  have hs (e : EdgeOf Lattice) : sign identityCode e = 1 := by
    obtain ⟨x,i⟩ := e
    fin_cases i <;> rfl
  constructor <;> intros <;>
    simp only [hs, fineRow, coarseRow, fine_bond_id, bond_id, face_id, one_mul, Prod.eta]
  have hf : faceSign identityCode = 1 := rfl
  simp [hf]

theorem RawLaws.comp {g O h k} (hh : RawLaws g O h) (hk : RawLaws g O k) :
    RawLaws g O (composeCode h k) := by
  constructor
  · intro e f
    rw [← symBond_comp, ← symBond_comp, hh.root, hk.root,
      ← fine_sign_comp g h k e, ← fine_sign_comp g h k f]
    ring
  · intro e f
    rw [← symEdge_comp, ← symEdge_comp, hh.root', hk.root',
      ← sign_comp h k e, ← sign_comp h k f]
    ring
  · intro r t
    rw [← fineRow_comp, ← coarseRow_comp, hh.isoM, hk.isoM,
      ← fine_sign_comp g h k r.2, ← sign_comp h k t.2]
    simp only [fineRow,coarseRow]
    ring
  · intro r t
    rw [← coarseRow_comp, ← coarseRow_comp, hh.isoN, hk.isoN,
      ← sign_comp h k r.2, ← sign_comp h k t.2]
    simp only [coarseRow]
    ring
  · intro Y t
    rw [← plaquette_comp, ← coarseRow_comp, hh.isoN', hk.isoN',
      ← faceSign_comp h k, ← sign_comp h k t.2]
    simp only [coarseRow]
    ring

theorem quarter_map (x : Lattice) : symMap quarterCode x = quarterTurn x := by
  ext i
  fin_cases i <;> rfl

theorem quarter_bond (e : EdgeOf Lattice) : symEdge quarterCode e = turnEdge e := by
  obtain ⟨x,i⟩ := e
  fin_cases i
  · rfl
  · apply Prod.ext
    · change symMap quarterCode (x + unitStep 1) = quarterTurn x - unitStep 0
      rw [quarter_map]
      rw [quarter_add,sub_eq_add_neg]
      congr 1
      ext j
      fin_cases j <;> rfl
    · rfl

theorem quarter_shift (g : StepGrid) : centreShift g quarterCode = g.offset := by
  ext i
  fin_cases i <;> simp [centreShift, quarter_map, StepGrid.twiceCentre, quarterTurn] <;> omega

theorem quarter_fine_bond (g : StepGrid) (e : EdgeOf Lattice) :
    g.symBond quarterCode e = ((turnEdge e).1 + g.offset, (turnEdge e).2) := by
  change ((symEdge quarterCode e).1 + centreShift g quarterCode, (symEdge quarterCode e).2) = _
  rw [quarter_bond, quarter_shift]

theorem quarter_sign (e : EdgeOf Lattice) : sign quarterCode e = turnSign e.2 := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> rfl

theorem quarter_face (Y : Lattice) : plaquetteEquiv quarterCode Y = quarterTurn Y - unitStep 0 := by
  change symMap quarterCode Y + plaquetteShift quarterCode = _
  rw [quarter_map, sub_eq_add_neg]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem RawLaws.quarter {g O} {ε ε' : EdgeCoef}
    (hr : O.root = edgeKer ε) (hr' : O.root' = edgeKer ε')
    (he : ε.IsTurnInvariant) (he' : ε'.IsTurnInvariant) (hO : O.IsCovariant g) :
    RawLaws g O quarterCode := by
  constructor
  · intro e f
    simp only [hr, quarter_fine_bond, quarter_sign, edgeKer, add_sub_add_right_eq_sub]
    exact he e f
  · intro e f
    simpa only [hr',quarter_bond,quarter_sign] using he' e f
  · intro r t
    simpa [fineRow,coarseRow,quarter_fine_bond,quarter_bond,quarter_sign] using
      hO.isoM_turn r.1 r.2 t
  · intro r t
    simpa [coarseRow,quarter_bond,quarter_sign] using hO.isoN_turn r t
  · intro Y t
    have hf : faceSign quarterCode = 1 := rfl
    simpa only [coarseRow,quarter_bond,quarter_sign,quarter_face,hf,one_mul] using
      hO.isoN_turn' Y t

theorem swap_map (x : Lattice) : symMap swapCode x = swapAxes x := by
  ext i
  fin_cases i <;> rfl

theorem swap_bond (e : EdgeOf Lattice) : symEdge swapCode e = swapEdge e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> rfl

theorem swap_shift {g : StepGrid} (hg : g.IsReflective) : centreShift g swapCode = 0 := by
  ext i
  have he := hg.2
  fin_cases i <;> simp [centreShift,swap_map,StepGrid.twiceCentre,swapAxes,he]

theorem swap_fine_bond {g : StepGrid} (hg : g.IsReflective) (e : EdgeOf Lattice) :
    g.symBond swapCode e = swapEdge e := by
  change ((symEdge swapCode e).1 + centreShift g swapCode, (symEdge swapCode e).2) = _
  rw [swap_shift hg,swap_bond,add_zero]

theorem swap_sign (e : EdgeOf Lattice) : sign swapCode e = 1 := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> rfl

theorem swap_face (Y : Lattice) : plaquetteEquiv swapCode Y = swapAxes Y := by
  change symMap swapCode Y + plaquetteShift swapCode = _
  have hz : plaquetteShift swapCode = 0 := by ext i; fin_cases i <;> rfl
  rw [swap_map,hz,add_zero]

theorem RawLaws.swap {g O} {ε ε' : EdgeCoef}
    (hr : O.root = edgeKer ε) (hr' : O.root' = edgeKer ε')
    (he : ε.swap = ε) (he' : ε'.swap = ε') (hg : g.IsReflective)
    (hO : O.IsSwapCovariant) : RawLaws g O swapCode := by
  constructor
  · intro e f
    rw [hr,swap_fine_bond hg,swap_fine_bond hg,swap_sign,swap_sign,one_mul,one_mul]
    have hh := swap_root he e f
    simpa [EdgeMove.sign,swapEdges,swapEdgeEquiv] using hh
  · intro e f
    rw [hr',swap_bond,swap_bond,swap_sign,swap_sign,one_mul,one_mul]
    have hh := swap_root he' e f
    simpa [EdgeMove.sign,swapEdges,swapEdgeEquiv] using hh
  · intro r t
    simpa [fineRow,coarseRow,swap_fine_bond hg,swap_bond,swap_sign] using
      hO.isoM r.1 r.2 t
  · intro r t
    simpa [coarseRow,swap_bond,swap_sign] using hO.isoN r t
  · intro Y t
    have hf : faceSign swapCode = -1 := rfl
    simpa only [coarseRow,swap_bond,swap_sign,swap_face,hf,mul_one,neg_one_mul] using
      hO.isoN' Y t

theorem raw_laws {D : StepData} {Cl : StepClass} {n L : ℕ} {σ : ℕ → ℕ → ℝ}
    {a W Kc P H : ℝ} {k : ℕ} (hr : D.IsRegular Cl n L σ a W Kc P H k)
    (h : Code) (hh : h ∈ D.sym) : RawLaws D.g D.O h := by
  obtain ⟨ε,κ,C,_,ho,hs⟩ := hr.kernels
  have ht := RawLaws.quarter ho.step.2.2.2.1 ho.step.2.2.2.2 ho.root.turn
    ho.root'.turn ho.covariant
  rcases hr.sym with hu | hr
  · obtain ⟨hg,hm,hε,hε'⟩ := hs hu
    have hw := RawLaws.swap ho.step.2.2.2.1 ho.step.2.2.2.2 hε hε' hg hm
    exact all_codes (RawLaws.id D.g D.O) (fun _ h => ht.comp h) hw h
  · rw [hr] at hh
    exact turn_codes (RawLaws.id D.g D.O) (fun _ h => ht.comp h) h hh

def coarseMove (h : Code) : EdgeMove Periods.plane (coarseSite h) where
  edge := coarseBond h
  reversed := fun e => reversed h e.2
  base e := congrArg Prod.fst (sym_edge_formula h e)
  tip := symEdge_tip h

def fineMove (g : StepGrid) (h : Code) : EdgeMove Periods.plane (fineSite g h) where
  edge := fineBond g h
  reversed := fun e => reversed h e.2
  base e := by
    change (symEdge h e).1 + centreShift g h =
      if reversed h e.2 then symMap h (Periods.plane.tip e) + centreShift g h
      else symMap h e.1 + centreShift g h
    rw [sym_edge_formula]
    split_ifs <;> rfl
  tip e := by
    change ((symEdge h e).1 + centreShift g h) + unitStep (symEdge h e).2 =
      if reversed h e.2 then symMap h e.1 + centreShift g h
      else symMap h (Periods.plane.tip e) + centreShift g h
    rw [add_right_comm, ← show Periods.plane.tip (symEdge h e) =
      (symEdge h e).1 + unitStep (symEdge h e).2 from rfl, symEdge_tip]
    split_ifs <;> rfl

theorem RawLaws.cut {g O h} (hl : RawLaws g O h) (ha : Admitted g h) (s : ℝ) :
    RawLaws g (O.cut g s) h := by
  classical
  constructor
  · intro e f
    simp only [StepOps.cut,fine_edgePlace_sym,placeMap_dist,hl.root]
    split_ifs <;> simp
  · intro e f
    simp only [StepOps.cut,coarsePlace_sym g h ha,placeMap_dist,hl.root']
    split_ifs <;> simp
  · intro r t
    have he : placeDist (edgePlace (fineRow g h r).2) (g.coarsePlace (coarseRow h t).2) =
        placeDist (edgePlace r.2) (g.coarsePlace t.2) := by
      simp [fineRow,coarseRow,fine_edgePlace_sym,coarsePlace_sym g h ha,placeMap_dist]
    simp only [StepOps.cut,Sum.elim_inl,he,hl.isoM]
    split_ifs with hq <;> simp [hq]
  · intro r t
    have he : placeDist (g.coarsePlace (coarseRow h r).2) (g.coarsePlace (coarseRow h t).2) =
        placeDist (g.coarsePlace r.2) (g.coarsePlace t.2) := by
      simp [coarseRow,coarsePlace_sym g h ha,placeMap_dist]
    simp only [StepOps.cut,Sum.elim_inl,he,hl.isoN]
    split_ifs with hq <;> simp [hq]
  · intro Y t
    have he : placeDist (g.plaquettePlace (plaquetteEquiv h Y))
        (g.coarsePlace (coarseRow h t).2) = placeDist (g.plaquettePlace Y) (g.coarsePlace t.2) := by
      simp [coarseRow,plaquettePlace_sym g h ha,coarsePlace_sym g h ha,placeMap_dist]
    simp only [StepOps.cut,Sum.elim_inr,he,hl.isoN']
    split_ifs with hq <;> simp [hq]

theorem RawLaws.row {g O h} (hl : RawLaws g O h) (c : ℝ) (r : RowOf Lattice) (x : Lattice) :
    rowKer unitStep c O.root (fineRow g h r) (g.symSite h x) =
      sign h r.2 * rowKer unitStep c O.root r x := by
  have he : KernelMoved (fineMove g h).edge (fineMove g h).edge
      (fineMove g h).sign (fineMove g h).sign O.root := hl.root
  have hrow := (fineMove g h).row_move (c₀ := c) he r x
  change rowKer unitStep c O.root (fineRow g h r) (g.symSite h x) =
    sign h r.2 * 1 * rowKer unitStep c O.root r x at hrow
  simpa only [mul_one] using hrow

theorem RawLaws.row' {g O h} (hl : RawLaws g O h) (c : ℝ) (r : RowOf Lattice)
    (Y : Lattice) :
    rowKer unitStep c O.root' (coarseRow h r) (symMap h Y) =
      sign h r.2 * rowKer unitStep c O.root' r Y := by
  have he : KernelMoved (coarseMove h).edge (coarseMove h).edge
      (coarseMove h).sign (coarseMove h).sign O.root' := hl.root'
  have hrow := (coarseMove h).row_move (c₀ := c) he r Y
  change rowKer unitStep c O.root' (coarseRow h r) (symMap h Y) =
    sign h r.2 * 1 * rowKer unitStep c O.root' r Y at hrow
  simpa only [mul_one] using hrow

theorem avg_sym {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) (h : Code)
    (ha : Admitted g h) (Y x : Lattice) :
    g.avg (symMap h Y) (g.symSite h x) = g.avg Y x := by
  unfold StepGrid.avg
  have he : g.symSite h x - g.mat *ᵥ symMap h Y = g.symSite h (x - g.mat *ᵥ Y) := by
    change symMap h x + centreShift g h - g.mat *ᵥ symMap h Y =
      symMap h (x - g.mat *ᵥ Y) + centreShift g h
    rw [mat_sym g h ha,sym_sub]
    abel
  rw [he,weight_sym hg h ha]

theorem gram_sym {g O h} (hl : RawLaws g O h) {A : ℕ → ℝ}
    (hg : g.IsRegular A) (ha : Admitted g h) (havg : O.avg = g.avg) (c : ℝ) (x y : Lattice) :
    O.gram unitStep c (g.symSite h x) (g.symSite h y) = O.gram unitStep c x y := by
  let e := fineMove g h
  have hrow : KernelMoved e.row (fineSite g h) e.rowSign (fun _ => 1)
      (rowKer unitStep c O.root) := by
    intro r x
    change _ = sign h r.2 * 1 * _
    rw [mul_one]
    exact hl.row c r x
  have hQ : KernelMoved (coarseSite h) (fineSite g h) (fun _ => 1) (fun _ => 1) O.avg := by
    intro Y x
    rw [havg,one_mul,one_mul]
    exact avg_sym hg h ha Y x
  unfold StepOps.gram
  have hr := kernel_mul_move (kernel_transpose_move hrow) hrow e.rowSign_sq x y
  have hq := kernel_mul_move (kernel_transpose_move hQ) hQ (fun _ => one_mul (1 : ℝ)) x y
  simp only [one_mul] at hr hq
  exact congrArg₂ (· + ·) hr hq

theorem cut_isoM_coarse {g O h} (hl : RawLaws g O h) (ha : Admitted g h) (s c : ℝ)
    (he : O.IsExact unitStep unitStep c) (Y : Lattice) (r : RowOf Lattice) :
    (O.cut g s).isoM (.inr (symMap h Y)) (coarseRow h r) =
      sign h r.2 * (O.cut g s).isoM (.inr Y) r := by
  classical
  have hm := hl.row' c r Y
  simp only [StepOps.cut,Sum.elim_inr,coarseRow,blockPlace_sym g h ha,
    coarsePlace_sym g h ha,placeMap_dist,he.isoM_coarse] at *
  split_ifs
  · exact hm
  · simp

end SigmaModel.ExpSquareSymmetry
