import ThreeHalo

/-!
Quantitative stability of the level 1/3 inequality for three intervals.
The distance is the sum of the endpoint errors after aligning left endpoints,
taking the better of the two possible orientations. Units are lengths.
-/

open Set MeasureTheory
namespace ThreeHalo
noncomputable section

/-- Origin at the first endpoint. M is total mass, a,b the first two lengths,
and g,h the actual gaps between successive black intervals. -/
def endpointCost (M a b g h : ℝ) : ℝ :=
  |a-M/5| + |a+g-3*M/4| + |a+g+b-21*M/20| +
  |a+g+b+h-11*M/5| + |M+g+h-27*M/10|

def cost (a b c u v : ℝ) : ℝ :=
  endpointCost (a+b+c) a b (u+(a+b)/2) (v+(b+c)/2)

lemma single_stability {a b c u v x y : ℝ}
    (xu : x ≤ u) (yv : y ≤ v) (xa : x ≤ 3*a/2)
    (h1 : y ≤ 3*(a+b+c)/2-v) (h2 : y ≤ b+3*c/2-u)
    (h3 : y ≤ 3*(a+b+c)/2+b-u-v) :
    cost a b c u v ≤ 21*(a+b+c)-20*(x+y) := by
  let M := a+b+c
  let g := u+(a+b)/2
  let h := v+(b+c)/2
  let R := u-x
  let S := v-y
  let I := 3*a/2-x
  let J := b+3*c/2-u-y
  let K := 3*M/2+b-u-v-y
  let L := 3*M/4-y
  have r : 0 ≤ R := sub_nonneg.mpr xu
  have s : 0 ≤ S := sub_nonneg.mpr yv
  have i : 0 ≤ I := sub_nonneg.mpr xa
  have j : 0 ≤ J := sub_nonneg.mpr h2
  have k : 0 ≤ K := sub_nonneg.mpr h3
  have l : 0 ≤ L := by unfold L M; linarith
  have balance : 3*R+S+2*I+2*J+K+L = 5*(21*M/20-x-y) := by
    unfold R S I J K L M
    ring
  have mm : ∀ z : ℝ, 30 * |z| = |30*z| := by
    intro z
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 30 by norm_num)]
  have id0 : 30*(a-M/5) = -12*R-4*S+12*I-8*J-4*K+16*L := by
    simp only [R,S,I,J,K,L,M]
    ring
  have bound0 : 30*|a-M/5| ≤ 12*R+4*S+12*I+8*J+4*K+16*L := by
    rw [mm, id0]
    exact abs_le.mpr ⟨by linarith only [r,s,i,j,k,l], by linarith only [r,s,i,j,k,l]⟩
  have id1 : 30*(a+g-3*M/4) = -30*J+30*L := by
    simp only [J,L,g,M]
    ring
  have bound1 : 30*|a+g-3*M/4| ≤ 30*J+30*L := by
    rw [mm, id1]
    exact abs_le.mpr ⟨by linarith only [r,s,i,j,k,l], by linarith only [r,s,i,j,k,l]⟩
  have id2 : 30*(a+g+b-21*M/20) = 12*R+24*S-12*I-42*J+24*K-6*L := by
    simp only [R,S,I,J,K,L,g,M]
    ring
  have bound2 : 30*|a+g+b-21*M/20| ≤ 12*R+24*S+12*I+42*J+24*K+6*L := by
    rw [mm, id2]
    exact abs_le.mpr ⟨by linarith only [r,s,i,j,k,l], by linarith only [r,s,i,j,k,l]⟩
  have id3 : 30*(a+g+b+h-11*M/5) = 18*R+56*S-18*I-38*J+26*K-44*L := by
    simp only [R,S,I,J,K,L,g,h,M]
    ring
  have bound3 : 30*|a+g+b+h-11*M/5| ≤ 18*R+56*S+18*I+38*J+26*K+44*L := by
    rw [mm, id3]
    exact abs_le.mpr ⟨by linarith only [r,s,i,j,k,l], by linarith only [r,s,i,j,k,l]⟩
  have id4 : 30*(M+g+h-27*M/10) = 18*R+36*S-18*I-18*J+6*K-24*L := by
    simp only [R,S,I,J,K,L,g,h,M]
    ring
  have bound4 : 30*|M+g+h-27*M/10| ≤ 18*R+36*S+18*I+18*J+6*K+24*L := by
    rw [mm, id4]
    exact abs_le.mpr ⟨by linarith only [r,s,i,j,k,l], by linarith only [r,s,i,j,k,l]⟩
  change |a-M/5| + |a+g-3*M/4| + |a+g+b-21*M/20| +
    |a+g+b+h-11*M/5| + |M+g+h-27*M/10| ≤ 21*M-20*(x+y)
  linarith only [balance,r,s,i,j,k,l,bound0,bound1,bound2,bound3,bound4]


/-- For the original orientation or its mirror, a small loss in covered
length implies a proportionally small displacement of the five free endpoints. -/
lemma fan_stability {s a b c u v Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : -(a+b)/2 ≤ u) (hr : -(b+c)/2 ≤ v)
    (below : Z ≤ len (fan s a b c u v)) (near : 3*(a+b+c) < Z) :
    min (cost a b c u v) (cost c b a v u) ≤ 61*(a+b+c)-20*Z := by
  have hu : 0 ≤ u := by
    by_contra! h
    linarith only [below,near,ha,hb,hc,merged_bound (s := s) ha hb hc hl hr h.le]
  have hv : 0 ≤ v := by
    by_contra! h
    have hh := merged_bound (s := -(s+u+2*b+v)) hc hb ha (u := v) (v := u)
      (by linarith) (by linarith) h.le
    linarith only [below,near,ha,hb,hc,hh,reflect_bound s a b c u v]
  have rx := gap_estimates (l := -s-u) (E := Neg.neg ⁻¹' X s a b c u v) hc hb ha hv hu
    (by
      intro z hz
      change -z ∈ X s a b c u v at hz
      rcases hz with ⟨⟨i,j⟩,⟨k,l⟩|⟨k,l⟩⟩
      · refine ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith,by linarith⟩⟩
      · refine ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith,by linarith⟩⟩)
  have hneg : len (Neg.neg ⁻¹' X s a b c u v) = len (X s a b c u v) := by
    have H : volume (Neg.neg ⁻¹' X s a b c u v) = volume (X s a b c u v) := by
      simpa using Real.volume_preimage_mul_left (a := -1) (by norm_num) (X s a b c u v)
    simp only [len,measureReal_def,H]
  rw [hneg] at rx
  obtain ⟨xu,xa,xpass,xact⟩ := rx
  obtain ⟨yv,yc,ypass,yact⟩ := gap_estimates (l := s+u+2*b) (E := Y s a b c u v) ha hb hc hu hv
    (by
      intro z hz
      rcases hz with ⟨⟨i,j⟩,⟨k,l⟩|⟨k,l⟩⟩
      · exact ⟨⟨i,j⟩, Or.inl ⟨k,l⟩⟩
      · exact ⟨⟨i,j⟩, Or.inr ⟨k,by linarith⟩⟩)
  have base := split_fan (s := s) ha hb hc hu hv
  by_cases h1 : 3*a/2 ≤ b/2+v ∨ 3*(c+b+a)/2-b/2-v-u < 0
  · have xb := xpass h1
    by_cases h2 : 3*c/2 ≤ b/2+u ∨ 3*(a+b+c)/2-b/2-u-v < 0
    · have yb := ypass h2
      linarith only [xa,xb,yb,yc,below,near,base]
    · push Not at h2
      obtain ⟨i,j,k⟩ := yact h2
      have hs := single_stability xu yv xa i j k
      refine le_trans (min_le_left _ _) ?_
      linarith only [hs,below,base]
  · push Not at h1
    obtain ⟨i,j,k⟩ := xact h1
    by_cases h2 : 3*c/2 ≤ b/2+u ∨ 3*(a+b+c)/2-b/2-u-v < 0
    · have hs := single_stability yv xu yc i j k
      refine le_trans (min_le_right _ _) ?_
      linarith only [hs,below,base]
    · push Not at h2
      obtain ⟨_,j',_⟩ := yact h2
      linarith only [j,j',xu,yv,ha,hb,hc,below,near,base]

/-- Endpoint displacement in the better orientation, with translation fixed
by putting the leftmost black endpoint at zero. All lengths are unscaled. -/
def displacement (l d e f g h : ℝ) : ℝ :=
  min (endpointCost (d-l+(f-e)+(h-g)) (d-l) (f-e) (e-d) (g-f))
      (endpointCost (d-l+(f-e)+(h-g)) (h-g) (f-e) (g-f) (e-d))

theorem stability {A : Set ℝ} {l d e f g h : ℝ}
    (a : l ≤ d) (p : d ≤ e) (b : e ≤ f) (q : f ≤ g) (c : g ≤ h)
    (hA : A =ᵐ[volume] three l d e f g h)
    (near : 3 * len A < len (halo A)) :
    displacement l d e f g h ≤ 20 * (61/20 * len A - len (halo A)) := by
  have lenA : len A = (d-l)+(f-e)+(h-g) := (measureReal_congr hA).trans
    (three_len a p b q c)
  rw [lenA,halo_ae hA] at near ⊢
  have sub := (halo_candidates a b c).trans (to_fan ..)
  have F := fan_stability (sub_nonneg.mpr a) (sub_nonneg.mpr b)
    (sub_nonneg.mpr c) (by linarith) (by linarith)
    (measureReal_mono sub (fan_finite ..).ne) near
  unfold cost at F
  rw [sub_add_cancel,sub_add_cancel] at F
  have t₁ : (h-g)+(f-e)+(d-l) = (d-l)+(f-e)+(h-g) := by ring
  have t₂ : g-f-(f-e+(h-g))/2+(h-g+(f-e))/2 = g-f := by ring
  have t₃ : e-d-(d-l+(f-e))/2+(f-e+(d-l))/2 = e-d := by ring
  rw [t₁,t₂,t₃] at F
  unfold displacement
  linarith only [F]

theorem equality_forces_zero_displacement {A : Set ℝ} {l d e f g h : ℝ}
    (a : l ≤ d) (p : d ≤ e) (b : e ≤ f) (q : f ≤ g) (c : g ≤ h)
    (hA : A =ᵐ[volume] three l d e f g h) (pos : 0 < len A)
    (eq : len (halo A) = 61/20 * len A) : displacement l d e f g h = 0 := by
  have hs := stability a p b q c hA (by linarith only [pos,eq])
  exact le_antisymm (by linarith only [hs,eq]) (by unfold displacement endpointCost; positivity)

/-- Attaining family for the stability bound. -/
def perturbed (t : ℝ) : Set ℝ :=
  three 0 (4+8*t/3) (15+5*t) (21-t) (44-22*t/3) (54-4*t)

lemma perturbed_covers {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 3/13) :
    Icc (-2-4*t/3) (59-7*t/3) ⊆ halo (perturbed t) := by
  intro x hx
  obtain ⟨left,right⟩ := hx
  rcases le_total x (6+4*t) with hu0|hl0
  · apply block_suffices (l:=0) (d:=(4+8*t/3)) (e:=(4+8*t/3)) (f:=(4+8*t/3)) (g:=(4+8*t/3)) (h:=(4+8*t/3)) (r:=(6+4*t))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      _ (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [perturbed, three, Ioc_self,union_empty]
    exact fun _ hx => Or.inl (Or.inl hx)
  rcases le_total x (15-5*t) with hu1|hl1
  · apply block_suffices (l:=0) (d:=(4+8*t/3)) (e:=(15+5*t)) (f:=(21-t)) (g:=(21-t)) (h:=(21-t)) (r:=(15-5*t))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      _ (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [perturbed, three, Ioc_self,union_empty]
    exact subset_union_left
  rcases le_total x (24-4*t) with hu2|hl2
  · apply block_suffices (l:=(15+5*t)) (d:=(21-t)) (e:=(21-t)) (f:=(21-t)) (g:=(21-t)) (h:=(21-t)) (r:=(9-9*t))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      _ (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [perturbed, three, Ioc_self,union_empty]
    exact fun _ hx => Or.inl (Or.inr hx)
  rcases le_total x (30) with hu3|hl3
  · exact block_suffices (l:=0) (d:=(4+8*t/3)) (e:=(15+5*t)) (f:=(21-t)) (g:=(44-22*t/3)) (h:=(54-4*t)) (r:=(30))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Subset.refl _) (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total x (39+t) with hu4|hl4
  · apply block_suffices (l:=(15+5*t)) (d:=(21-t)) (e:=(44-22*t/3)) (f:=(54-4*t)) (g:=(54-4*t)) (h:=(54-4*t)) (r:=(24-4*t))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      _ (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [perturbed, three, Ioc_self,union_empty]
    rintro _ (hi|hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · apply block_suffices (l:=(44-22*t/3)) (d:=(54-4*t)) (e:=(54-4*t)) (f:=(54-4*t)) (g:=(54-4*t)) (h:=(54-4*t)) (r:=(15+5*t))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      _ (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [perturbed, three, Ioc_self,union_empty]
    exact subset_union_right

/-- For each loss between zero and 3/13, there is a length-20 example
for which the sum of endpoint errors is exactly twenty times the loss. -/
theorem stability_sharp {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 3/13) :
    admissible (perturbed t) ∧ len (perturbed t) = 20 ∧
    len (halo (perturbed t)) = 61-t ∧
    displacement 0 (4+8*t/3) (15+5*t) (21-t) (44-22*t/3) (54-4*t) = 20*t := by
  have a : (0:ℝ) ≤ 4+8*t/3 := by linarith
  have p : 4+8*t/3 ≤ 15+5*t := by linarith
  have b : 15+5*t ≤ 21-t := by linarith
  have q : 21-t ≤ 44-22*t/3 := by linarith
  have c : 44-22*t/3 ≤ 54-4*t := by linarith
  have eqL : len (perturbed t) = 20 := by
    unfold perturbed
    rw [three_len a p b q c]
    ring
  have low : 61-t ≤ len (halo (perturbed t)) := by
    have fin : volume (halo (perturbed t)) < ⊤ := bounded_halo a b c
    have bound := measureReal_mono (perturbed_covers lo hi) fin.ne
    rw [Real.volume_real_Icc_of_le (by linarith)] at bound
    unfold len
    linarith
  have eqD : displacement 0 (4+8*t/3) (15+5*t) (21-t) (44-22*t/3) (54-4*t) = 20*t := by
    unfold displacement
    have normal : endpointCost (4+8*t/3-0+(21-t-(15+5*t))+(54-4*t-(44-22*t/3)))
        (4+8*t/3-0) (21-t-(15+5*t)) (15+5*t-(4+8*t/3)) (44-22*t/3-(21-t)) = 20*t := by
      unfold endpointCost
      rw [abs_of_nonneg (by linarith : 0 ≤ 4+8*t/3-0-
        (4+8*t/3-0+(21-t-(15+5*t))+(54-4*t-(44-22*t/3)))/5)]
      have x₁ : ∀ r : ℝ, 0 ≤ r → |r| = r := fun _ h => abs_of_nonneg h
      have x₂ : ∀ r : ℝ, r ≤ 0 → |r| = -r := fun _ h => abs_of_nonpos h
      rw [x₁ _ (by linarith), x₂ _ (by linarith), x₂ _ (by linarith), x₂ _ (by linarith)]
      ring
    rw [normal, min_eq_left]
    · unfold endpointCost
      have h₀ : 20*t ≤ |54-4*t-(44-22*t/3)-
          (4+8*t/3-0+(21-t-(15+5*t))+(54-4*t-(44-22*t/3)))/5| :=
        le_trans (by linarith) (le_abs_self _)
      repeat' first | apply le_add_of_le_of_nonneg _ (abs_nonneg _) | exact h₀
  refine ⟨⟨by linarith,0,(4+8*t/3),(15+5*t),(21-t),(44-22*t/3),(54-4*t),a,p,b,q,c,Filter.EventuallyEq.rfl⟩,eqL,?_,eqD⟩
  have H := stability (A := perturbed t) a p b q c Filter.EventuallyEq.rfl
      (by linarith only [lo,hi,low,eqL])
  linarith only [H,eqD,eqL,low]

#print axioms ThreeHalo.stability_sharp

#print axioms ThreeHalo.stability
#print axioms ThreeHalo.equality_forces_zero_displacement

end
end ThreeHalo
