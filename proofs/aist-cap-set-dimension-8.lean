import OMAStatements.S_aist_cap_set_dimension_8

/-!
# A 512-point cap in eight dimensions over the field of three elements

The cap is the published FunSearch construction of Bernardino Romera-Paredes
and coauthors, Nature, DOI 10.1038/s41586-023-06924-6. The authors supplied
the points in their google-deepmind/funsearch repository. This Lean certificate
by KoaOkano verifies their construction and the stated lower bound.
The coordinate data are cap_set/n8_size512.txt at commit
cc53f274237d7ab05c19df939edbc1f9616a7c19 of google-deepmind/funsearch.
-/

namespace FunSearchCap
open OMA.S_aist_cap_set_dimension_8
abbrev Point := Fin 8 → ZMod 3

def decode (a : ℕ) (i : Fin 8) : ZMod 3 := (a / 3^i.val : ℕ)
def encode (v : Point) : ℕ := (v 0).val + 3*((v 1).val + 3*((v 2).val + 3*((v 3).val + 3*((v 4).val + 3*((v 5).val + 3*((v 6).val + 3*((v 7).val)))))))

-- The bit at each ternary code records membership in the published set.
private def mask : ℕ := 9655364418463625175401912465773424351840571332077378540744022519887807291706909952303191228819341742556826625175908774026028604761501715337591989206659071262951468669286193655657140932047587018441971943772787619160693474595663400526771158884645779450860636780434966144737314929543773161954810883407406249982413597729291354056559853751655542363003503643974825380357575003670467130467000948185351472566798604152850775000166594884525937768885174348872910032843744711566196193972743421249654522748630883476396081000180861209585549706910115421943817153423451511066582793392607234492906085039697475856619710233029381272575308099841306383506147630887741873846784667730445694031731337115248171619744306817599977236680588832953708717318146905639122871565908240323324430891067733657905763492904825628139397188011729616572664077026316504648199990372302601806080906731131903782196556145027638162764845695956120192090321904416932616472001327558020920131858300417717040153778709107202989153738755702067957242027256305746720458799337183702410841029304946782547087897518241875247351767926038838184829435093953599852247868428647516704991089977733321574073748077286989815072738216262607615202695527129305431973448964443033415370015984668926328984722961893596645155258548113174312044572030386002798735671601640776388060556889465718666290499560923586311597845100136421072647046470358984734350149147827630940772103102035256267788088533246785393666083994584314821227021122058943508132612324565703890429545126841741544215081324366778005586978005862331019879857610940701521893535384265572934606858417005446871421316437449696129959492649019533598319473985189956492088605181374214244876000125273314587238011767947323267671465567187114258248743729699418242246594156309799761739372994865536038546172070208428020820226657775667424480340517259183393563504343471590002517067931399800092455623675127551309979663899437387282827535580807044330759694386717575670336840270199599040696742861140903796888618139648
private def covered (a : ℕ) : Bool := mask.testBit (encode (decode a))
private def safe (a b : ℕ) : Bool := a == b || !(mask.testBit (encode (-(decode a + decode b))))

private def b0 : List ℕ := [40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80]
private def b1 : List ℕ := [256, 257, 259, 260, 265, 266, 268, 269, 382, 383, 385, 386, 388, 389, 397, 398]
private def b2 : List ℕ := [463, 464, 466, 467, 469, 470, 478, 479, 499, 500, 502, 503, 508, 509, 511, 512]
private def b3 : List ℕ := [598, 599, 601, 602, 604, 605, 613, 614, 679, 680, 682, 683, 685, 686, 694, 695]
private def b4 : List ℕ := [751, 752, 754, 755, 775, 776, 802, 803, 831, 834, 840, 843, 855, 867, 870, 882]
private def b5 : List ℕ := [912, 915, 921, 924, 936, 948, 951, 963, 991, 992, 1020, 1023, 1047, 1050, 1056, 1059]
private def b6 : List ℕ := [1071, 1108, 1109, 1137, 1140, 1152, 1189, 1190, 1234, 1235, 1263, 1266, 1290, 1293, 1299, 1302]
private def b7 : List ℕ := [1314, 1324, 1325, 1380, 1383, 1395, 1405, 1406, 1471, 1472, 1474, 1475, 1495, 1496, 1522, 1523]
private def b8 : List ℕ := [1551, 1554, 1569, 1572, 1575, 1596, 1599, 1602, 1632, 1635, 1650, 1653, 1656, 1677, 1680, 1683]
private def b9 : List ℕ := [1711, 1712, 1740, 1743, 1767, 1770, 1785, 1788, 1791, 1837, 1838, 1866, 1869, 1872, 1918, 1919]
private def b10 : List ℕ := [1954, 1955, 1983, 1986, 2010, 2013, 2028, 2031, 2034, 2053, 2054, 2109, 2112, 2115, 2134, 2135]
private def b11 : List ℕ := [2203, 2204, 2212, 2213, 2221, 2222, 2248, 2249, 2283, 2292, 2301, 2304, 2313, 2328, 2331, 2340]
private def b12 : List ℕ := [2364, 2373, 2382, 2385, 2394, 2409, 2412, 2421, 2437, 2438, 2472, 2481, 2499, 2508, 2517, 2520]
private def b13 : List ℕ := [2529, 2566, 2567, 2598, 2601, 2610, 2647, 2648, 2680, 2681, 2715, 2724, 2742, 2751, 2760, 2763]
private def b14 : List ℕ := [2772, 2782, 2783, 2841, 2844, 2853, 2863, 2864, 2923, 2924, 2935, 2936, 2944, 2945, 2971, 2972]
private def b15 : List ℕ := [3003, 3015, 3084, 3096, 3160, 3161, 3192, 3204, 3219, 3231, 3280, 3281, 3283, 3284, 3289, 3290]
private def b16 : List ℕ := [3307, 3308, 3361, 3362, 3364, 3365, 3370, 3371, 3388, 3389, 3403, 3404, 3435, 3447, 3462, 3474]
private def b17 : List ℕ := [3523, 3524, 3550, 3551, 3553, 3554, 3559, 3560, 3604, 3605, 3631, 3632, 3634, 3635, 3640, 3641]
private def b18 : List ℕ := [3652, 3653, 3655, 3656, 3673, 3674, 3700, 3701, 3732, 3735, 3813, 3816, 3889, 3890, 3921, 3924]
private def b19 : List ℕ := [3948, 3951, 4009, 4010, 4018, 4019, 4021, 4022, 4045, 4046, 4090, 4091, 4099, 4100, 4102, 4103]
private def b20 : List ℕ := [4126, 4127, 4132, 4133, 4164, 4167, 4191, 4194, 4261, 4262, 4279, 4280, 4288, 4289, 4291, 4292]
private def b21 : List ℕ := [4342, 4343, 4360, 4361, 4369, 4370, 4372, 4373, 4387, 4388, 4396, 4397, 4405, 4406, 4432, 4433]
private def b22 : List ℕ := [4467, 4476, 4485, 4491, 4500, 4512, 4518, 4527, 4548, 4557, 4566, 4572, 4581, 4593, 4599, 4608]
private def b23 : List ℕ := [4621, 4622, 4656, 4665, 4683, 4692, 4701, 4707, 4716, 4753, 4754, 4782, 4788, 4797, 4834, 4835]
private def b24 : List ℕ := [4864, 4865, 4899, 4908, 4926, 4935, 4944, 4950, 4959, 4969, 4970, 5025, 5031, 5040, 5050, 5051]
private def b25 : List ℕ := [5107, 5108, 5122, 5123, 5131, 5132, 5158, 5159, 5187, 5202, 5268, 5283, 5347, 5348, 5376, 5391]
private def b26 : List ℕ := [5403, 5418, 5467, 5468, 5470, 5471, 5479, 5480, 5497, 5498, 5548, 5549, 5551, 5552, 5560, 5561]
private def b27 : List ℕ := [5578, 5579, 5590, 5591, 5619, 5634, 5646, 5661, 5713, 5714, 5737, 5738, 5740, 5741, 5749, 5750]
private def b28 : List ℕ := [5794, 5795, 5818, 5819, 5821, 5822, 5830, 5831, 5836, 5837, 5842, 5843, 5860, 5861, 5887, 5888]
private def b29 : List ℕ := [5916, 5922, 5997, 6003, 6076, 6077, 6105, 6111, 6132, 6138, 6199, 6200, 6205, 6206, 6208, 6209]
private def b30 : List ℕ := [6235, 6236, 6280, 6281, 6286, 6287, 6289, 6290, 6316, 6317, 6319, 6320, 6348, 6354, 6375, 6381]
private def b31 : List ℕ := [6451, 6452, 6469, 6470, 6475, 6476, 6478, 6479, 6532, 6533, 6550, 6551, 6556, 6557, 6559, 6560]

private def codes : List ℕ := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31
private def safeRow (a : ℕ) : Bool := codes.all (safe a)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check0 : b0.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check1 : b1.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check2 : b2.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check3 : b3.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check4 : b4.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check5 : b5.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check6 : b6.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check7 : b7.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check8 : b8.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check9 : b9.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check10 : b10.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check11 : b11.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check12 : b12.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check13 : b13.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check14 : b14.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check15 : b15.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check16 : b16.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check17 : b17.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check18 : b18.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check19 : b19.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check20 : b20.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check21 : b21.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check22 : b22.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check23 : b23.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check24 : b24.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check25 : b25.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check26 : b26.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check27 : b27.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check28 : b28.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check29 : b29.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check30 : b30.all safeRow = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem check31 : b31.all safeRow = true := by decide +kernel

private theorem append_checks {as bs : List ℕ} (ha : as.all safeRow = true)
    (hb : bs.all safeRow = true) : (as ++ bs).all safeRow = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem all_pairs : codes.all safeRow = true :=
  append_checks (as := b0) check0 (
    append_checks (as := b1) check1 (
    append_checks (as := b2) check2 (
    append_checks (as := b3) check3 (
    append_checks (as := b4) check4 (
    append_checks (as := b5) check5 (
    append_checks (as := b6) check6 (
    append_checks (as := b7) check7 (
    append_checks (as := b8) check8 (
    append_checks (as := b9) check9 (
    append_checks (as := b10) check10 (
    append_checks (as := b11) check11 (
    append_checks (as := b12) check12 (
    append_checks (as := b13) check13 (
    append_checks (as := b14) check14 (
    append_checks (as := b15) check15 (
    append_checks (as := b16) check16 (
    append_checks (as := b17) check17 (
    append_checks (as := b18) check18 (
    append_checks (as := b19) check19 (
    append_checks (as := b20) check20 (
    append_checks (as := b21) check21 (
    append_checks (as := b22) check22 (
    append_checks (as := b23) check23 (
    append_checks (as := b24) check24 (
    append_checks (as := b25) check25 (
    append_checks (as := b26) check26 (
    append_checks (as := b27) check27 (
    append_checks (as := b28) check28 (
    append_checks (as := b29) check29 (
    append_checks (as := b30) check30 (
    check31)))))))))))))))))))))))))))))))

private def witness : Finset Point := codes.toFinset.image decode

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem witness_card : witness.card=512 := by
  have hid : ∀ a ∈ codes, encode (decode a)=a := by
    have h : codes.all (fun a => encode (decode a) == a) = true := by decide +kernel
    simpa only [List.all_eq_true, beq_iff_eq] using h
  have hinj : Set.InjOn decode (↑codes.toFinset : Set ℕ) := by
    intro a ha b hb hab
    rw [←hid a (List.mem_toFinset.mp ha),←hid b (List.mem_toFinset.mp hb),hab]
  rw [witness,Finset.card_image_of_injOn hinj]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem witness_cap : IsCap witness := by
  have hcover : codes.all covered = true := by decide +kernel
  intro x hx y hy z hz hxy _ _ hsum
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  have hab : a ≠ b := by intro e; exact hxy (congrArg decode e)
  have hg := (List.all_eq_true.mp (List.all_eq_true.mp all_pairs a (List.mem_toFinset.mp ha))
    b (List.mem_toFinset.mp hb))
  have hm := List.all_eq_true.mp hcover c (List.mem_toFinset.mp hc)
  have e : -(decode a + decode b) = decode c := by
    exact neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact hsum)
  change mask.testBit (encode (decode c)) = true at hm
  unfold safe at hg
  rw [e,hm] at hg
  simp [hab] at hg

end FunSearchCap

theorem OMA.solution : type_of% @OMA.S_aist_cap_set_dimension_8.main := by
  apply le_csSup (s:= {k : ℕ | ∃ S : Finset FunSearchCap.Point,
    OMA.S_aist_cap_set_dimension_8.IsCap S ∧ S.card=k})
  · refine ⟨Fintype.card FunSearchCap.Point,?_⟩
    rintro k ⟨S,_,rfl⟩
    exact Finset.card_le_univ S
  · exact ⟨FunSearchCap.witness,FunSearchCap.witness_cap,FunSearchCap.witness_card⟩
