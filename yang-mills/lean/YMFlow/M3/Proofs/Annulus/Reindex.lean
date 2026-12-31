module

public import YMFlow.M3.Proofs.Annulus.Contract
public import YMFlow.M3.Proofs.Annulus.VMom

/-!
# l.annulus, helper: the cubic graph as a sum over the shapes of the two vertices and the translations (B:970)

A cubic graph whose lines may depend on the separation `x = y - y'` of the centres (the varied line `G̊^χ_x` of
B:952; `xSummand`, of which `cubicSummand` is the case of lines independent of `x`) is, at the order `t²`,
`Σ_{q,r,(n₁,n₂,n₃)} Σ_L ψ(x)[t^{n₁}]Φ'''_e(u_q)[t^{n₂}]Φ'''_f(u_r)[t^{n₃}]Π_bL_b`, `L` the links (`Contract`), and
with the second vertex written as a translate of a configuration at the origin
`Σ_{δ,δ'} Σ_{(s,s')} a(s)a'(s') Σ_v h(s,s',v)` (`Phi3_shL`).
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Ward (T3 tT)

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Lines depending on the separation of the centres -/

/-- The separation `y - y'` of the centres of the two vertices of a term of the cubic graph. -/
def sepX (i : FLab N) (l : Fin 5 → FLab N) : Dir → ℝ :=
  (1 / 3 : ℝ) • (midpt i.1 + midpt (l 0).1 + midpt (l 1).1) - (1 / 3 : ℝ) • (midpt (l 2).1 + midpt (l 3).1 + midpt (l 4).1)

/-- A term of the cubic graph whose lines may depend on the separation `x` of the centres. -/
def xSummand (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) : ℝ :=
  ψ (sepX (cellF p.1) p.2) *
    coefProd ![phiVert W X ![cellF p.1, p.2 0, p.2 1], phiVert W X ![p.2 2, p.2 3, p.2 4],
      fun m => G (sepX (cellF p.1) p.2) 0 m (cellF p.1).1 (p.2 2).1 (cellF p.1).2 (p.2 2).2,
      fun m => G (sepX (cellF p.1) p.2) 1 m (p.2 0).1 (p.2 3).1 (p.2 0).2 (p.2 3).2,
      fun m => G (sepX (cellF p.1) p.2) 2 m (p.2 1).1 (p.2 4).1 (p.2 1).2 (p.2 4).2] n

lemma cubicSummand_eq (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (G₀ G₁ G₂ : TKer N (Link ℤ) (Link ℤ))
    (n : Fin 3) (p : (Dir × LieIdx N) × (Fin 5 → FLab N)) :
    (oneLatticePhi W X).cubicSummand ψ G₀.labFF G₁.labFF G₂.labFF n p =
      xSummand W X ψ (fun _ => ![G₀, G₁, G₂]) n p := rfl

/-! ## Links and colours -/

/-- The links of a term: the direction of the link in the cell and the five other links. -/
abbrev LCfg : Type := Dir × (Fin 5 → Link ℤ)

/-- The links of the first vertex. -/
def lnkE (L : LCfg) : Fin 3 → Link ℤ := ![((0 : Pt ℤ), L.1), L.2 0, L.2 1]

/-- The links of the second vertex. -/
def lnkF (L : LCfg) : Fin 3 → Link ℤ := ![L.2 2, L.2 3, L.2 4]

/-- Labels = links and colours. -/
def labEquiv (N : ℕ) : (Dir × LieIdx N) × (Fin 5 → FLab N) ≃ LCfg × ((Fin 3 → LieIdx N) × (Fin 3 → LieIdx N)) where
  toFun p := ((p.1.1, fun k => (p.2 k).1), (![p.1.2, (p.2 0).2, (p.2 1).2], ![(p.2 2).2, (p.2 3).2, (p.2 4).2]))
  invFun q := ((q.1.1, q.2.1 0), ![(q.1.2 0, q.2.1 1), (q.1.2 1, q.2.1 2), (q.1.2 2, q.2.2 0), (q.1.2 3, q.2.2 1),
    (q.1.2 4, q.2.2 2)])
  left_inv p := by
    obtain ⟨⟨d, a⟩, l⟩ := p
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> rfl
  right_inv q := by
    obtain ⟨⟨d, l⟩, α, β⟩ := q
    refine Prod.ext (Prod.ext rfl (funext fun k => ?_)) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;>
      fin_cases k <;> rfl

/-- The separation of the centres of the configuration of links. -/
def sepL (L : LCfg) : Dir → ℝ := centre3 (lnkE L) - centre3 (lnkF L)

lemma sepX_eq (q : LCfg × ((Fin 3 → LieIdx N) × (Fin 3 → LieIdx N))) :
    sepX (cellF ((labEquiv N).symm q).1) ((labEquiv N).symm q).2 = sepL q.1 := by
  simp only [sepX, sepL, centre3, lnkE, lnkF, cellF, labEquiv, Equiv.coe_fn_symm_mk, Fin.sum_univ_three]
  rfl

/-- The colour sum of a term with given links (`Contract.config_T3` for the lines at the separation). -/
lemma colour_sum (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (n : Fin 3) (L : LCfg) :
    ∑ ab : (Fin 3 → LieIdx N) × (Fin 3 → LieIdx N), xSummand W X ψ G n ((labEquiv N).symm (L, ab)) =
      ψ (sepL L) * (∑ α : Fin 3 → LieIdx N, ∑ β : Fin 3 → LieIdx N,
        T3.mk (phiVert W X (fun k => (lnkE L k, α k))) * T3.mk (phiVert W X (fun k => (lnkF L k, β k))) *
          ∏ b, T3.mk (fun m => G (sepL L) b m (lnkE L b) (lnkF L b) (α b) (β b))) n := by
  rw [Fintype.sum_prod_type, YMFlow.Lib.Ward.T3.finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [YMFlow.Lib.Ward.T3.finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hx := sepX_eq (N := N) (L, (α, β))
  unfold xSummand
  rw [hx, YMFlow.Lib.Ward.T3.coefProd_five, Fin.prod_univ_three, ← mul_assoc, ← mul_assoc]
  congr 3

/-! ## The pieces -/

/-- `[t²]` of a product of three elements of `ℝ[t]/(t³)`. -/
lemma T3_mul3_two (A B H : T3) :
    (A * B * H) 2 = ∑ k : Fin 3 × Fin 3 × Fin 3,
      if (k.1 : ℕ) + k.2.1 + k.2.2 = 2 then A k.1 * B k.2.1 * H k.2.2 else 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [YMFlow.Lib.Ward.T3.mul_apply2, YMFlow.Lib.Ward.T3.mul_apply1, YMFlow.Lib.Ward.T3.mul_apply0]
  ring

/-- The lines of a configuration in the frames of the centres, `Π_b (e^{U_b·D⁽¹⁾}e^{U'_b·D⁽²⁾}Fr_b)(x)` at the
colours `(q_b, r_b)`, in `ℝ[t]/(t³)`. -/
def lineH (X : Lie N) (G : Fin 3 → TKer N (Link ℤ) (Link ℤ)) (e f : Fin 3 → Link ℤ) (q r : Fin 3 → LieIdx N) : T3 :=
  ∏ b, ∑ γ, tT (fun t => (NormedSpace.exp ((phase (centre3 e - centre3 f) (midpt (e b) - centre3 e)
      (midpt (f b) - centre3 f)) • zfrak X t) : LieEnd N) (q b) γ) *
    tT (fun t => (G b).frame X linkSites linkSites t (e b) (f b) γ (r b))

/-- A piece of a term of the cubic graph at the order `t²`: the colours `q`, `r` and the orders
`k = (n₁,n₂,n₃)` of the two vertices and of the lines. -/
def piece (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3)
    (L : LCfg) : ℝ :=
  if (k.1 : ℕ) + k.2.1 + k.2.2 = 2 then
    ψ (sepL L) * (taylorCoeff k.1 (fun t => Phi3 W X t (lnkE L) (fun b => lieBasis N (q b))) *
      taylorCoeff k.2.1 (fun t => Phi3 W X t (lnkF L) (fun b => lieBasis N (r b))) *
        lineH X (G (sepL L)) (lnkE L) (lnkF L) q r k.2.2)
  else 0

lemma colour_sum_two (hLF : M3.LineFrame.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (hG : ∀ x b, (G x b).CommColourX X) (L : LCfg) :
    ∑ ab : (Fin 3 → LieIdx N) × (Fin 3 → LieIdx N), xSummand W X ψ G 2 ((labEquiv N).symm (L, ab)) =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3, piece W X ψ G q r k L := by
  rw [colour_sum, config_T3 hLF W X (lnkE L) (lnkF L) (G (sepL L)) (hG (sepL L)),
    YMFlow.Lib.Ward.T3.finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [YMFlow.Lib.Ward.T3.finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [T3_mul3_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold piece lineH
  split_ifs
  · rfl
  · rw [mul_zero]

/-- **The cubic graph by pieces**: `Σ_p xSummand = Σ_{q,r,k} Σ_L piece`, for summable terms and pieces. -/
theorem xGraph_pieces (hLF : M3.LineFrame.Stmt N) (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (hG : ∀ x b, (G x b).CommColourX X)
    (hs : Summable (xSummand W X ψ G 2)) (hp : ∀ q r k, Summable (piece W X ψ G q r k)) :
    ∑' p, xSummand W X ψ G 2 p =
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3,
        ∑' L, piece W X ψ G q r k L := by
  rw [← (labEquiv N).symm.tsum_eq]
  have hs' : Summable (fun q => xSummand W X ψ G 2 ((labEquiv N).symm q)) :=
    hs.comp_injective (labEquiv N).symm.injective
  rw [hs'.tsum_prod' fun L => (hasSum_fintype _).summable]
  simp only [tsum_fintype, colour_sum_two hLF W X ψ G hG]
  rw [Summable.tsum_finsetSum fun q _ => summable_sum fun r _ => summable_sum fun k _ => hp q r k]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Summable.tsum_finsetSum fun r _ => summable_sum fun k _ => hp q r k]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Summable.tsum_finsetSum fun k _ => hp q r k]

/-! ## Shapes and translations -/

/-- The directions of a vertex: of the link at the origin and of the two others. -/
abbrev D3 : Type := Dir × Dir × Dir

/-- The configuration of a vertex with the link `(0, δ₀)` at the origin. -/
def shp (δ : D3) (s : Pt ℤ × Pt ℤ) : Fin 3 → Link ℤ := vcfg ((0 : Pt ℤ), δ.1) δ.2.1 δ.2.2 s

/-- The links of a term from the shapes of the two vertices and the translation `-v` of the second. -/
def cfgOf (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) : LCfg :=
  (w.1.1.1, ![(w.2.1.1.1, w.1.1.2.1), (w.2.1.1.2, w.1.1.2.2), YMFlow.Lib.Misc.tl (-w.2.2) ((0 : Pt ℤ), w.1.2.1),
    YMFlow.Lib.Misc.tl (-w.2.2) (w.2.1.2.1, w.1.2.2.1), YMFlow.Lib.Misc.tl (-w.2.2) (w.2.1.2.2, w.1.2.2.2)])

/-- The links of a term ↔ the shapes and the translation. -/
def cfgEquiv : ((D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) ≃ LCfg where
  toFun := cfgOf
  invFun L := (((L.1, (L.2 0).2, (L.2 1).2), ((L.2 2).2, (L.2 3).2, (L.2 4).2)),
    ((((L.2 0).1, (L.2 1).1), ((L.2 3).1 - (L.2 2).1, (L.2 4).1 - (L.2 2).1)), -(L.2 2).1))
  left_inv w := by
    obtain ⟨⟨⟨d, i₁, i₂⟩, ⟨d', j₁, j₂⟩⟩, ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩, v⟩ := w
    simp only [cfgOf, YMFlow.Lib.Misc.tl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
    ext <;> simp
  right_inv L := by
    obtain ⟨d, l⟩ := L
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp [cfgOf, YMFlow.Lib.Misc.tl]

lemma lnkE_cfgOf (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) :
    lnkE (cfgOf w) = shp w.1.1 w.2.1.1 := by
  funext k; fin_cases k <;> rfl

lemma lnkF_cfgOf (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) :
    lnkF (cfgOf w) = fun k => YMFlow.Lib.Misc.tl (-w.2.2) (shp w.1.2 w.2.1.2 k) := by
  funext k; fin_cases k <;> rfl

/-- The separation of the centres: `x = y(s) - y'(s') + v`. -/
lemma sepL_cfgOf (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) :
    sepL (cfgOf w) = ptR w.2.2 + (centre3 (shp w.1.1 w.2.1.1) - centre3 (shp w.1.2 w.2.1.2)) := by
  rw [sepL, lnkE_cfgOf, lnkF_cfgOf, YMFlow.Lib.Ward.centre3_shL]
  have h : ptR (-w.2.2) = -ptR w.2.2 := by funext i; simp [ptR]
  rw [h]
  abel

/-- The weight of a vertex: `[t^n]Φ'''` of the shape at the colours `q`. -/
def wgt (W : LocalTerms N c Cj) (X : Lie N) (δ : D3) (q : Fin 3 → LieIdx N) (n : Fin 3) (s : Pt ℤ × Pt ℤ) : ℝ :=
  taylorCoeff n (fun t => Phi3 W X t (shp δ s) (fun b => lieBasis N (q b)))

/-- The lines of a piece as a function of the shapes and the translation. -/
def lineP (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (n : Fin 3)
    (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) : ℝ :=
  ψ (sepL (cfgOf w)) * lineH X (G (sepL (cfgOf w))) (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r n

lemma piece_cfgOf (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3)
    (hk : (k.1 : ℕ) + k.2.1 + k.2.2 = 2) (w : (D3 × D3) × ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ) :
    piece W X ψ G q r k (cfgOf w) =
      wgt W X w.1.1 q k.1 w.2.1.1 * wgt W X w.1.2 r k.2.1 w.2.1.2 * lineP X ψ G q r k.2.2 w := by
  unfold piece wgt lineP
  rw [if_pos hk]
  have hF : (fun t => Phi3 W X t (lnkF (cfgOf w)) (fun b => lieBasis N (r b))) =
      fun t => Phi3 W X t (shp w.1.2 w.2.1.2) (fun b => lieBasis N (r b)) := by
    funext t
    rw [lnkF_cfgOf]
    exact YMFlow.Lib.Ward.Phi3_shL W X t _ _ _
  rw [hF, lnkE_cfgOf]
  ring

/-- **The shapes and the translations**: `Σ_L piece = Σ_{δ,δ'} Σ_{(s,s')} a(s)a'(s') Σ_v h(s,s',v)`. -/
theorem piece_tsum (W : LocalTerms N c Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3)
    (hk : (k.1 : ℕ) + k.2.1 + k.2.2 = 2) (hp : Summable (piece W X ψ G q r k)) :
    ∑' L, piece W X ψ G q r k L =
      ∑ δ : D3 × D3, ∑' ss : (Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ),
        wgt W X δ.1 q k.1 ss.1 * wgt W X δ.2 r k.2.1 ss.2 *
          ∑' v : Pt ℤ, lineP X ψ G q r k.2.2 (δ, ss, v) := by
  rw [← cfgEquiv.tsum_eq]
  have h1 : Summable (fun w => piece W X ψ G q r k (cfgEquiv w)) := hp.comp_injective cfgEquiv.injective
  have e : (fun w => piece W X ψ G q r k (cfgEquiv w)) = fun w =>
      wgt W X w.1.1 q k.1 w.2.1.1 * wgt W X w.1.2 r k.2.1 w.2.1.2 * lineP X ψ G q r k.2.2 w :=
    funext fun w => piece_cfgOf W X ψ G q r k hk w
  rw [e] at h1 ⊢
  rw [h1.tsum_prod' fun δ => h1.prod_factor δ, tsum_fintype]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have h2 := h1.prod_factor δ
  rw [h2.tsum_prod' fun ss => h2.prod_factor ss]
  refine tsum_congr fun ss => ?_
  dsimp only
  rw [tsum_mul_left]

end YMFlow.M3.Proofs.Annulus
