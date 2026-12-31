module

public import SigmaModel.Proofs.Replace.Filling.Cell
public import SigmaModel.Proofs.Replace.Filling.MeshGlue
public import SigmaModel.Proofs.Replace.Filling.MeshCosts
public import SigmaModel.Proofs.Replace.Filling.Translation
public import SigmaModel.Proofs.Replace.Mesh.Geometry
public import SigmaModel.Proofs.Replace.Mesh.Projection

/-! CompactReplaceDyadicFill (P2:L1393–1398).
Mesh cells share one sample on each segment and one filled configuration
serves the chord and both energy estimates. -/

public section

open SigmaModel.Compact SigmaModel.Replace SigmaModel.ReplaceFilling

namespace SigmaModel.ReplaceFilling

private theorem mesh_chord_fill {N : ℕ} (G : Mesh N) {C H : ℝ} (hG : G.Valid C)
    (hH : 0 < H) (hfill : ∀ c : MeshCell, 1 ≤ c.side →
      ∀ q : Config (Site 0 0) 3, ∀ A : ℝ, 0 ≤ A → A ≤ 100 →
      (∀ e ∈ insideBonds c.boundary, chord q e ≤ A/c.side) →
      ∃ v : Config (Site 0 0) 3, (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
        ∀ e ∈ c.bonds, chord v e ≤ H*A/c.side)
    (q : Config (Site 0 0) 3) :
    ∃ v : Config (Site 0 0) 3,
      (∀ x ∉ (MeshCell.mk 0 N).sites \ (MeshCell.mk 0 N).boundary, v x = q x) ∧
      ∀ c ∈ G.cells, ∀ e ∈ c.bonds, chord v e ≤ (8*H+1)/c.side ∧
        chord v e ≤ (8*H+1)*(∑ b ∈ G.arcs c, chord q b)/c.side := by
  classical
  obtain ⟨u,hu,hub⟩ := mesh_segment_gluing G hG q
  let T (c : MeshCell) := ∑ b ∈ G.arcs c, chord q b
  let A (c : MeshCell) := min (2*Real.pi) (Real.pi*T c)
  have hT (c) : 0 ≤ T c := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hlocal (c : MeshCell) (hc : c ∈ G.cells) :
      ∃ w : Config (Site 0 0) 3, (∀ x ∉ c.sites \ c.boundary, w x = u x) ∧
        ∀ e ∈ c.bonds, chord w e ≤ H*A c/c.side := by
    obtain ⟨k,hk⟩ := (hG.1.1 c hc).2.1
    have hc' : 1 ≤ c.side := by rw [hk]; exact Nat.one_le_pow _ _ (by decide)
    apply hfill c hc' u (A c)
    · exact le_min (by positivity) (mul_nonneg Real.pi_pos.le (hT c))
    · have h := Real.pi_lt_four
      exact (min_le_left _ _).trans (by linarith)
    · intro e he
      obtain ⟨h₁,h₂⟩ := hub c hc e he
      dsimp only [A]
      rcases le_total (2*Real.pi) (Real.pi*T c) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
  let w (c : MeshCell) : Config (Site 0 0) 3 :=
    if hc : c ∈ G.cells then Classical.choose (hlocal c hc) else u
  have hw (c) (hc : c ∈ G.cells) :=
    Classical.choose_spec (hlocal c hc)
  have hwu (c) (hc : c ∈ G.cells) (x) (hx : x ∉ c.sites \ c.boundary) :
      w c x = u x := by
    simpa only [w,dite_eq_left hc] using (hw c hc).1 x hx
  obtain ⟨v,hv,hv'⟩ := mesh_cell_gluing G hG.1 u w hwu
  refine ⟨v,fun x hx => (hv x hx).trans (hu x hx),fun c hc e he => ?_⟩
  obtain ⟨he₁,he₂⟩ := mem_inside_bonds.mp he
  have hchord : chord v e = chord (w c) e := by rw [chord,chord,hv' c hc _ he₁,hv' c hc _ he₂]
  rw [hchord]
  have hb : chord (w c) e ≤ H*A c/c.side := by
    simpa only [w,dite_eq_left hc] using (hw c hc).2 e he
  have hp : Real.pi < 4 := Real.pi_lt_four
  constructor
  · refine hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h := mul_le_mul_of_nonneg_left (min_le_left (2*Real.pi) (Real.pi*T c)) hH.le
    dsimp only [A]
    exact h.trans (by nlinarith)
  · refine hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h := mul_le_mul_of_nonneg_left (min_le_right (2*Real.pi) (Real.pi*T c)) hH.le
    have h' := mul_le_mul_of_nonneg_right (show H*Real.pi ≤ 8*H+1 by nlinarith) (hT c)
    dsimp only [A]
    nlinarith

private theorem centered_dyadic_fill
    (hm : CompactReplaceMeshGeometry.Stmt) (hp : CompactReplaceMeshProjection.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      let c := MeshCell.mk 0 (2^k)
      ∀ q : Config (Site 0 0) 3, ∃ v : Config (Site 0 0) 3,
        (∀ x ∉ c.sites \ c.boundary, v x = q x) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ e ∈ insideBonds c.boundary, chord q e ≤ B) →
          ∀ e ∈ c.bonds, chord v e ≤ C*B) ∧
        ∀ j : ℝ, j = 2 ∨ j = p →
          let S := ∑ e ∈ insideBonds c.boundary, chord q e^j
          ∑ e ∈ c.bonds, chord v e^j ≤
            C * min ((c.side : ℝ)*S) ((c.side : ℝ)^(1/j)*S^(1-1/j)) := by
  obtain ⟨C₁,hC₁,hm⟩ := hm
  obtain ⟨C₂,hC₂,hp⟩ := hp C₁ hC₁
  obtain ⟨H,hH,hfill⟩ := CompactReplaceCellFill.proof
  let D := 8*H+1
  let M := max 1 C₂
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hM : 1 ≤ M := le_max_left _ _
  let C := 32*D^3*M^3 + D*M
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k hk c q
  obtain ⟨G,hG⟩ := hm k hk
  obtain ⟨proj,arcs,hG'⟩ := hp k hk G hG
  let G' : Mesh (2^k) := {G with projection := proj, arcs := arcs}
  have hGM : G'.Valid M := by
    have hle : C₂ ≤ M := le_max_right _ _
    obtain ⟨hgeom,hproj⟩ := hG'
    refine ⟨?_,?_⟩
    · obtain ⟨a,b,c,d,e,f,g,i,h⟩ := hgeom
      refine ⟨a,b,c,d,e,f,g,i,fun n hn => (h n hn).trans ?_⟩
      gcongr
    · obtain ⟨a,b,c,d⟩ := hproj
      refine ⟨fun x hx => ⟨(a x hx).1,(a x hx).2.trans ?_⟩,b,c,fun n e => (d n e).trans hle⟩
      gcongr
  obtain ⟨v,hv,hv'⟩ := mesh_chord_fill G' hGM hH hfill q
  refine ⟨v,hv,?_,?_⟩
  · intro B hB hqb e he
    obtain ⟨c',hc',he'⟩ := hGM.1.2.1 e he
    have hside : (0:ℝ) < c'.side := by
      obtain ⟨l,hl⟩ := (hGM.1.1 c' hc').2.1
      rw [hl]
      positivity
    have hT : ∑ b ∈ G'.arcs c', chord q b ≤ M*c'.side*B := by
      calc
        _ ≤ ∑ _b ∈ G'.arcs c', B := Finset.sum_le_sum (fun b hb =>
          hqb b ((hGM.2.1 c' hc').1 hb))
        _ = ((G'.arcs c').card : ℝ)*B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hGM.2.1 c' hc').2 hB
    refine ((hv' c' hc' e he').2).trans ?_
    apply (div_le_iff₀ hside).mpr
    have h₁ := mul_le_mul_of_nonneg_left hT (show 0 ≤ D by linarith)
    have h₂ : D*M ≤ C := by dsimp [C]; nlinarith [show 0 ≤ 32*D^3*M^3 by positivity]
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hB) hside.le
    linarith [h₁, h₃]
  · intro j hj S
    have hj₁ : 2 ≤ j := by rcases hj with rfl | rfl <;> norm_num [p]
    have hj₂ : j ≤ 3 := by rcases hj with rfl | rfl <;> norm_num [p]
    refine (mesh_total_cost G' hGM hM hD hj₁ hj₂ v q hv').trans ?_
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) (by positivity))
    dsimp [C]
    have h := mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ M by linarith)
    linarith

end SigmaModel.ReplaceFilling

namespace SigmaModel

private theorem dyadic_from_mesh (hm : CompactReplaceMeshGeometry.Stmt)
    (hp : CompactReplaceMeshProjection.Stmt) : CompactReplaceDyadicFill.Stmt := by
  obtain ⟨C,hC,hfill⟩ := centered_dyadic_fill hm hp
  refine ⟨C,hC,fun k hk a => ?_⟩
  intro c q
  let q' (x : Site 0 0) := q (a+x)
  obtain ⟨w,hw,hwB,hwJ⟩ := hfill k hk q'
  let v (x : Site 0 0) := w (x-a)
  have hv (x : Site 0 0) : v (a+x) = w x := by dsimp [v]; rw [add_sub_cancel_left]
  have hvChord (e : Bond 0) : chord v (translateBond a e) = chord w e := by
    rw [translate_chord]
    simp only [chord,hv]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx
    have he : a+(x-a) = x := by abel
    have hx' : x-a ∉ (MeshCell.mk 0 (2^k)).sites \ (MeshCell.mk 0 (2^k)).boundary := by
      intro h
      apply hx
      obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp h
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,?_⟩
      · rw [← he]; exact (translate_sites a (x-a) (2^k)).mpr hs
      · intro h'
        apply hb
        exact (translate_boundary a (x-a) (2^k)).mp (he.symm ▸ h')
    exact (hw _ hx').trans (congrArg q he)
  · intro B hB hqB e he
    let e' := (translateBond a).symm e
    have heq : translateBond a e' = e := (translateBond a).apply_symm_apply e
    have hqB' (b : Bond 0) (hb : b ∈ insideBonds (MeshCell.mk 0 (2^k)).boundary) :
        chord q' b ≤ B := by
      rw [← translate_chord]
      exact hqB _ ((translate_boundary_bonds a (2^k) b).mpr hb)
    have he' : e' ∈ (MeshCell.mk 0 (2^k)).bonds :=
      (translate_bonds a (2^k) e').mp (heq.symm ▸ he)
    rw [← heq,hvChord]
    exact hwB B hB hqB' e' he'
  · intro j hj S
    have hS := translate_sum (translate_boundary_bonds a (2^k)) q j
    have hE := translate_sum (translate_bonds a (2^k)) v j
    have hvE : ∑ e ∈ (MeshCell.mk 0 (2^k)).bonds, chord (fun x => v (a+x)) e^j =
        ∑ e ∈ (MeshCell.mk 0 (2^k)).bonds, chord w e^j := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [chord,hv]
    change (∑ e ∈ (MeshCell.mk a (2^k)).bonds, chord v e^j) ≤ _
    rw [hE,hvE]
    dsimp only [S]
    rw [hS]
    exact hwJ j hj

theorem CompactReplaceDyadicFill.proof : CompactReplaceDyadicFill.Stmt :=
  dyadic_from_mesh CompactReplaceMeshGeometry.proof CompactReplaceMeshProjection.proof

end SigmaModel
