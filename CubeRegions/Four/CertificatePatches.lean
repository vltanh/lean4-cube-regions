module

public import CubeRegions.Four.CertificateTypes

/-! Each mask sets bit `i` for a cube containing the point. The base-six
digits of a patch index select violated faces of the outside cubes, in increasing
cube order starting with the least significant digit. Face `2*j` uses rotation
column `j` and face `2*j+1` its negative. Empty patches refer to the circuit
table. Occupied patches carry their global component label and a strict point.
The cut and join lists refer to local patch indices. -/

@[expose] public section

namespace CubeRegions.Four.Certificate

def mask01 : MaskData where
  patches := #[
    .empty 0, .empty 0, .empty 1,
    .empty 0, .empty 0, .empty 0,
    .empty 2, .occupied 1 ⟨-10, -8, -3, 11⟩, .empty 6,
    .empty 7, .empty 8, .occupied 2 ⟨-9, -10, 4, 11⟩,
    .empty 11, .occupied 3 ⟨-4, -9, -10, 11⟩, .empty 6,
    .empty 14, .empty 15, .empty 16,
    .empty 2, .empty 17, .empty 6,
    .empty 18, .empty 19, .empty 18,
    .empty 20, .occupied 4 ⟨-1133, -625, -1719, 1755⟩, .empty 6,
    .occupied 5 ⟨-26, 0, -27, 28⟩, .empty 15, .empty 23,
    .empty 2, .empty 24, .empty 6,
    .empty 25, .empty 26, .empty 27,
    .occupied 6 ⟨10, 8, 3, 11⟩, .empty 31, .empty 1,
    .empty 32, .occupied 7 ⟨9, 10, -4, 11⟩, .empty 35,
    .empty 36, .empty 36, .empty 36,
    .empty 7, .empty 36, .empty 36,
    .empty 11, .empty 31, .empty 37,
    .empty 32, .empty 37, .empty 37,
    .occupied 8 ⟨4, 9, 10, 11⟩, .empty 17, .empty 40,
    .empty 32, .empty 19, .empty 41,
    .empty 42, .empty 31, .empty 42,
    .empty 32, .empty 42, .empty 23,
    .occupied 9 ⟨1133, 625, 1719, 1755⟩, .empty 31, .occupied 10 ⟨26, 0, 27, 28⟩,
    .empty 32, .empty 26, .empty 41,
    .empty 45, .empty 46, .empty 1,
    .empty 45, .empty 45, .empty 35,
    .empty 47, .empty 46, .empty 48,
    .empty 7, .empty 49, .occupied 11 ⟨-625, -1719, 1133, 1755⟩,
    .empty 11, .empty 46, .occupied 12 ⟨27, -26, 0, 28⟩,
    .empty 54, .empty 49, .empty 16,
    .empty 55, .empty 17, .empty 55,
    .empty 55, .empty 55, .empty 55,
    .empty 47, .empty 46, .empty 56,
    .empty 54, .empty 49, .empty 23,
    .empty 47, .empty 46, .occupied 13 ⟨35, -35, 35, 53⟩,
    .empty 25, .empty 26, .occupied 14 ⟨0, -27, 26, 28⟩,
    .empty 58, .empty 59, .empty 1,
    .empty 60, .occupied 15 ⟨625, 1719, -1133, 1755⟩, .empty 35,
    .empty 58, .empty 63, .empty 64,
    .empty 7, .empty 8, .empty 65,
    .empty 11, .empty 66, .empty 66,
    .empty 66, .empty 66, .empty 66,
    .empty 58, .empty 17, .empty 64,
    .occupied 16 ⟨-27, 26, 0, 28⟩, .empty 19, .empty 65,
    .empty 58, .empty 69, .empty 56,
    .occupied 17 ⟨-35, 35, -35, 53⟩, .occupied 18 ⟨0, 27, -26, 28⟩, .empty 23,
    .empty 58, .empty 71, .empty 71,
    .empty 71, .empty 26, .empty 71,
    .empty 72, .empty 72, .empty 1,
    .empty 72, .empty 73, .empty 35,
    .empty 74, .empty 75, .empty 76,
    .empty 7, .empty 73, .occupied 19 ⟨-8, -3, 10, 11⟩,
    .empty 11, .empty 75, .empty 78,
    .empty 78, .empty 73, .empty 16,
    .occupied 20 ⟨-3, 10, 8, 11⟩, .empty 17, .empty 40,
    .occupied 21 ⟨-1719, 1133, 625, 1755⟩, .empty 73, .occupied 22 ⟨-10, 4, 9, 11⟩,
    .empty 20, .empty 82, .empty 56,
    .empty 82, .empty 73, .empty 23,
    .empty 83, .empty 83, .empty 83,
    .empty 83, .empty 26, .empty 83,
    .empty 84, .empty 59, .empty 1,
    .empty 85, .occupied 23 ⟨8, 3, -10, 11⟩, .empty 87,
    .empty 84, .empty 88, .empty 88,
    .empty 7, .empty 8, .empty 87,
    .empty 11, .occupied 24 ⟨3, -10, -8, 11⟩, .occupied 25 ⟨1719, -1133, -625, 1755⟩,
    .empty 85, .occupied 26 ⟨10, -4, -9, 11⟩, .empty 87,
    .empty 84, .empty 17, .empty 92,
    .empty 92, .empty 19, .empty 87,
    .empty 93, .empty 93, .empty 93,
    .empty 93, .empty 93, .empty 23,
    .empty 84, .empty 24, .empty 94,
    .empty 94, .empty 26, .empty 87]
  cuts := [
    ⟨7, 11, 3⟩, ⟨7, 13, 4⟩, ⟨7, 25, 5⟩,
    ⟨11, 83, 9⟩, ⟨11, 155, 10⟩, ⟨13, 25, 12⟩,
    ⟨13, 193, 13⟩, ⟨25, 27, 21⟩, ⟨27, 135, 22⟩,
    ⟨36, 40, 28⟩, ⟨36, 54, 29⟩, ⟨36, 66, 30⟩,
    ⟨40, 112, 33⟩, ⟨40, 184, 34⟩, ⟨54, 66, 38⟩,
    ⟨54, 162, 39⟩, ⟨66, 68, 43⟩, ⟨68, 104, 44⟩,
    ⟨83, 107, 50⟩, ⟨83, 155, 51⟩, ⟨86, 104, 52⟩,
    ⟨86, 194, 53⟩, ⟨104, 107, 57⟩, ⟨112, 136, 61⟩,
    ⟨112, 184, 62⟩, ⟨129, 135, 67⟩, ⟨129, 165, 68⟩,
    ⟨135, 136, 70⟩, ⟨155, 167, 77⟩, ⟨162, 165, 79⟩,
    ⟨162, 167, 80⟩, ⟨165, 167, 81⟩, ⟨184, 196, 86⟩,
    ⟨193, 194, 89⟩, ⟨193, 196, 90⟩, ⟨194, 196, 91⟩]
  joins := []
  roots := #[
    7, 11, 13, 25, 27, 36, 40, 54, 66, 68, 83, 86, 104, 107, 112, 129, 135, 136, 155, 162,
    165, 167, 184, 193, 194, 196]

def mask02 : MaskData where
  patches := #[
    .empty 95, .empty 96, .empty 97,
    .empty 98, .empty 99, .empty 100,
    .empty 101, .occupied 27 ⟨-929, -308, -347, 755⟩, .empty 97,
    .occupied 28 ⟨-521, -1029, 247, 871⟩, .empty 104, .empty 105,
    .empty 95, .empty 106, .empty 97,
    .empty 107, .empty 108, .empty 109,
    .empty 110, .empty 111, .empty 97,
    .empty 112, .empty 113, .empty 114,
    .empty 115, .occupied 27 ⟨-1027, -249, -520, 869⟩, .empty 97,
    .empty 117, .empty 118, .occupied 29 ⟨-57, -20, -84, 81⟩,
    .empty 95, .empty 121, .empty 97,
    .empty 122, .empty 113, .empty 123,
    .occupied 30 ⟨929, 308, 347, 755⟩, .empty 96, .occupied 31 ⟨521, 1029, -247, 871⟩,
    .empty 126, .empty 127, .empty 100,
    .empty 101, .empty 128, .empty 129,
    .empty 126, .empty 104, .empty 130,
    .empty 131, .empty 106, .empty 132,
    .empty 126, .empty 108, .empty 133,
    .empty 110, .empty 128, .empty 134,
    .empty 126, .empty 135, .empty 114,
    .empty 115, .empty 128, .empty 136,
    .empty 126, .empty 118, .empty 133,
    .occupied 30 ⟨1027, 249, 520, 869⟩, .empty 121, .empty 138,
    .empty 126, .occupied 32 ⟨57, 20, 84, 81⟩, .empty 123,
    .empty 141, .empty 96, .empty 142,
    .empty 98, .empty 127, .empty 100,
    .empty 101, .empty 143, .empty 142,
    .occupied 28 ⟨-869, -2726, 630, 2181⟩, .empty 104, .empty 146,
    .empty 141, .empty 106, .empty 142,
    .occupied 33 ⟨120, -263, -10, 235⟩, .empty 108, .empty 146,
    .empty 110, .empty 143, .empty 142,
    .empty 112, .empty 149, .empty 150,
    .empty 115, .empty 143, .empty 142,
    .empty 117, .empty 118, .empty 146,
    .empty 141, .empty 121, .empty 142,
    .occupied 34 ⟨20, -84, 57, 81⟩, .occupied 35 ⟨57, -133, 309, 282⟩, .empty 123,
    .empty 153, .empty 96, .occupied 31 ⟨869, 2726, -630, 2181⟩,
    .empty 156, .empty 127, .empty 100,
    .empty 101, .empty 157, .empty 129,
    .empty 156, .empty 158, .empty 105,
    .empty 153, .empty 106, .empty 132,
    .empty 156, .empty 159, .empty 160,
    .empty 110, .empty 157, .occupied 36 ⟨-120, 263, 10, 235⟩,
    .empty 156, .empty 158, .empty 114,
    .empty 115, .empty 157, .occupied 37 ⟨-20, 84, -57, 81⟩,
    .empty 156, .empty 158, .occupied 38 ⟨-57, 133, -309, 282⟩,
    .empty 153, .empty 121, .empty 138,
    .empty 156, .empty 158, .empty 123,
    .empty 165, .empty 96, .empty 166,
    .empty 167, .empty 127, .empty 100,
    .empty 101, .occupied 39 ⟨-168, 25, 50, 135⟩, .empty 129,
    .empty 167, .empty 104, .empty 105,
    .empty 165, .empty 106, .empty 132,
    .empty 167, .empty 108, .empty 169,
    .empty 110, .occupied 40 ⟨-46, 17, 23, 40⟩, .occupied 41 ⟨-23, 46, 17, 40⟩,
    .empty 167, .occupied 42 ⟨-11, 71, 137, 131⟩, .empty 114,
    .empty 115, .empty 174, .empty 175,
    .empty 167, .empty 118, .empty 169,
    .empty 165, .empty 121, .empty 138,
    .empty 167, .occupied 43 ⟨290, 480, 1823, 1435⟩, .empty 176,
    .occupied 44 ⟨168, -25, -50, 135⟩, .empty 96, .empty 178,
    .empty 98, .empty 127, .empty 100,
    .empty 101, .empty 179, .empty 178,
    .empty 180, .empty 181, .empty 105,
    .occupied 45 ⟨46, -17, -23, 40⟩, .empty 106, .empty 178,
    .occupied 46 ⟨23, -46, -17, 40⟩, .empty 181, .occupied 47 ⟨11, -71, -137, 131⟩,
    .empty 110, .empty 179, .empty 178,
    .empty 112, .empty 181, .empty 114,
    .empty 115, .empty 179, .empty 178,
    .empty 117, .empty 186, .occupied 48 ⟨-290, -480, -1823, 1435⟩,
    .empty 187, .empty 121, .empty 178,
    .empty 188, .empty 181, .empty 123]
  cuts := [
    ⟨7, 9, 102⟩, ⟨7, 151, 103⟩, ⟨25, 29, 116⟩,
    ⟨29, 137, 119⟩, ⟨29, 209, 120⟩, ⟨36, 38, 124⟩,
    ⟨36, 180, 125⟩, ⟨66, 70, 137⟩, ⟨70, 106, 139⟩,
    ⟨70, 178, 140⟩, ⟨81, 87, 144⟩, ⟨81, 105, 145⟩,
    ⟨87, 105, 147⟩, ⟨87, 195, 148⟩, ⟨105, 106, 151⟩,
    ⟨106, 178, 152⟩, ⟨110, 128, 154⟩, ⟨110, 134, 155⟩,
    ⟨128, 134, 161⟩, ⟨128, 164, 162⟩, ⟨134, 137, 163⟩,
    ⟨137, 209, 164⟩, ⟨151, 163, 168⟩, ⟨163, 164, 170⟩,
    ⟨163, 166, 171⟩, ⟨164, 166, 172⟩, ⟨166, 178, 173⟩,
    ⟨180, 192, 177⟩, ⟨192, 195, 182⟩, ⟨192, 197, 183⟩,
    ⟨195, 197, 184⟩, ⟨197, 209, 185⟩]
  joins := [
    ⟨7, 25, ⟨-361, -106, -164, 285⟩⟩, ⟨9, 81, ⟨-164, -361, 106, 285⟩⟩,
    ⟨36, 66, ⟨361, 106, 164, 285⟩⟩, ⟨38, 110, ⟨164, 361, -106, 285⟩⟩]
  roots := #[
    7, 9, 29, 36, 38, 70, 87, 105, 106, 128, 134, 137, 151, 163, 164, 166, 178, 180, 192, 195,
    197, 209]

def mask03 : MaskData where
  patches := #[
    .empty 0, .occupied 49 ⟨-229, -216, 11, 267⟩, .empty 189,
    .empty 18, .occupied 50 ⟨-2253, -1215, -3378, 3463⟩, .empty 27,
    .occupied 51 ⟨229, 216, -11, 267⟩, .empty 36, .empty 37,
    .empty 190, .empty 42, .occupied 52 ⟨2253, 1215, 3378, 3463⟩,
    .empty 45, .occupied 53 ⟨-153, -424, 273, 430⟩, .empty 191,
    .empty 55, .empty 192, .occupied 54 ⟨75, -126, 149, 183⟩,
    .occupied 55 ⟨153, 424, -273, 430⟩, .empty 63, .empty 66,
    .empty 193, .occupied 56 ⟨-75, 126, -149, 183⟩, .empty 71,
    .empty 72, .empty 194, .empty 78,
    .occupied 57 ⟨-3529, 2397, 1441, 3721⟩, .empty 82, .empty 83,
    .empty 195, .empty 196, .occupied 58 ⟨3529, -2397, -1441, 3721⟩,
    .empty 92, .empty 93, .empty 94]
  cuts := [
    ⟨1, 4, 5⟩, ⟨1, 13, 9⟩, ⟨4, 22, 22⟩,
    ⟨6, 11, 30⟩, ⟨6, 18, 33⟩, ⟨11, 17, 44⟩,
    ⟨13, 17, 50⟩, ⟨18, 22, 61⟩]
  joins := []
  roots := #[
    1, 4, 6, 11, 13, 17, 18, 22, 27, 32]

def mask04 : MaskData where
  patches := #[
    .empty 197, .empty 198, .empty 199,
    .empty 200, .empty 201, .empty 202,
    .empty 203, .occupied 59 ⟨-46, -17, -23, 40⟩, .empty 207,
    .occupied 60 ⟨-71, -137, -11, 131⟩, .empty 201, .occupied 61 ⟨-17, -23, -46, 40⟩,
    .empty 211, .empty 212, .empty 213,
    .empty 214, .empty 201, .empty 215,
    .empty 216, .occupied 62 ⟨-263, -10, -120, 235⟩, .empty 219,
    .empty 220, .empty 201, .empty 221,
    .empty 222, .empty 223, .empty 224,
    .empty 225, .empty 201, .empty 226,
    .empty 227, .empty 228, .empty 229,
    .empty 230, .empty 201, .empty 231,
    .occupied 63 ⟨46, 17, 23, 40⟩, .empty 198, .occupied 64 ⟨71, 137, 11, 131⟩,
    .empty 200, .occupied 65 ⟨17, 23, 46, 40⟩, .empty 238,
    .empty 203, .empty 239, .empty 207,
    .empty 240, .empty 241, .empty 238,
    .occupied 66 ⟨263, 10, 120, 235⟩, .empty 212, .empty 244,
    .empty 245, .empty 246, .empty 238,
    .empty 216, .empty 247, .empty 248,
    .empty 249, .empty 250, .empty 238,
    .empty 251, .empty 223, .empty 252,
    .empty 225, .empty 253, .empty 238,
    .empty 227, .empty 254, .empty 229,
    .empty 255, .empty 256, .empty 238,
    .empty 257, .empty 198, .empty 258,
    .empty 200, .empty 259, .empty 260,
    .empty 203, .empty 261, .empty 262,
    .occupied 67 ⟨-480, -1823, 290, 1435⟩, .empty 241, .empty 260,
    .occupied 68 ⟨84, -57, 20, 81⟩, .empty 212, .empty 244,
    .occupied 69 ⟨133, -309, 57, 282⟩, .empty 246, .empty 260,
    .empty 216, .empty 268, .empty 269,
    .empty 220, .empty 250, .empty 260,
    .empty 270, .empty 223, .empty 271,
    .empty 225, .empty 253, .empty 260,
    .empty 227, .empty 268, .empty 229,
    .occupied 70 ⟨-20, -84, 57, 81⟩, .occupied 71 ⟨-249, -520, 1027, 869⟩, .empty 260,
    .empty 273, .empty 198, .occupied 72 ⟨480, 1823, -290, 1435⟩,
    .empty 276, .empty 277, .empty 202,
    .empty 203, .empty 278, .empty 207,
    .empty 279, .empty 277, .empty 280,
    .empty 281, .empty 212, .empty 244,
    .empty 282, .empty 277, .empty 215,
    .empty 216, .occupied 73 ⟨-84, 57, -20, 81⟩, .occupied 74 ⟨-133, 309, -57, 282⟩,
    .empty 220, .empty 277, .empty 221,
    .empty 281, .empty 223, .occupied 75 ⟨20, 84, -57, 81⟩,
    .empty 225, .empty 277, .occupied 76 ⟨249, 520, -1027, 869⟩,
    .empty 227, .empty 287, .empty 229,
    .empty 288, .empty 277, .empty 231,
    .empty 289, .empty 198, .empty 290,
    .empty 200, .occupied 77 ⟨25, 50, 168, 135⟩, .empty 292,
    .empty 203, .empty 293, .empty 207,
    .empty 294, .empty 241, .empty 292,
    .empty 295, .empty 212, .empty 244,
    .empty 296, .empty 246, .empty 292,
    .empty 216, .occupied 78 ⟨-2726, 630, 869, 2181⟩, .empty 297,
    .empty 220, .empty 250, .empty 292,
    .empty 298, .empty 223, .empty 297,
    .empty 299, .empty 253, .empty 292,
    .empty 227, .occupied 78 ⟨-1029, 247, 521, 871⟩, .empty 229,
    .empty 296, .occupied 71 ⟨-308, -347, 929, 755⟩, .empty 292,
    .empty 301, .empty 198, .empty 302,
    .empty 200, .empty 303, .empty 202,
    .empty 203, .empty 304, .empty 207,
    .empty 305, .empty 303, .occupied 79 ⟨-25, -50, -168, 135⟩,
    .occupied 80 ⟨2726, -630, -869, 2181⟩, .empty 212, .empty 244,
    .empty 307, .empty 303, .empty 215,
    .empty 216, .empty 308, .empty 309,
    .empty 220, .empty 303, .empty 221,
    .occupied 80 ⟨1029, -247, -521, 871⟩, .empty 223, .empty 309,
    .empty 225, .empty 303, .occupied 76 ⟨308, 347, -929, 755⟩,
    .empty 227, .empty 311, .empty 312,
    .empty 307, .empty 303, .empty 231]
  cuts := [
    ⟨7, 9, 204⟩, ⟨7, 11, 205⟩, ⟨7, 19, 206⟩,
    ⟨9, 11, 208⟩, ⟨9, 81, 209⟩, ⟨11, 191, 210⟩,
    ⟨19, 127, 217⟩, ⟨19, 163, 218⟩, ⟨36, 38, 232⟩,
    ⟨36, 40, 233⟩, ⟨36, 48, 234⟩, ⟨38, 40, 235⟩,
    ⟨38, 110, 236⟩, ⟨40, 148, 237⟩, ⟨48, 84, 242⟩,
    ⟨48, 192, 243⟩, ⟨81, 87, 263⟩, ⟨81, 105, 264⟩,
    ⟨84, 87, 265⟩, ⟨84, 192, 266⟩, ⟨87, 105, 267⟩,
    ⟨105, 106, 272⟩, ⟨110, 128, 274⟩, ⟨110, 134, 275⟩,
    ⟨127, 128, 283⟩, ⟨127, 163, 284⟩, ⟨128, 134, 285⟩,
    ⟨134, 137, 286⟩, ⟨148, 178, 291⟩, ⟨175, 178, 300⟩,
    ⟨191, 209, 306⟩, ⟨204, 209, 310⟩]
  joins := [
    ⟨106, 178, ⟨-106, -164, 361, 285⟩⟩, ⟨137, 209, ⟨106, 164, -361, 285⟩⟩,
    ⟨163, 175, ⟨-361, 106, 164, 285⟩⟩, ⟨192, 204, ⟨361, -106, -164, 285⟩⟩]
  roots := #[
    7, 9, 11, 19, 36, 38, 40, 48, 81, 84, 87, 105, 106, 110, 127, 128, 134, 137, 148, 163,
    191, 192]

def mask05 : MaskData where
  patches := #[
    .empty 2, .occupied 81 ⟨-2397, -1441, -3529, 3721⟩, .empty 6,
    .empty 313, .empty 15, .empty 314,
    .occupied 82 ⟨2397, 1441, 3529, 3721⟩, .empty 31, .empty 315,
    .empty 32, .empty 316, .empty 41,
    .empty 47, .empty 46, .occupied 83 ⟨126, -149, 75, 183⟩,
    .empty 54, .empty 49, .occupied 84 ⟨-1215, -3378, 2253, 3463⟩,
    .empty 58, .empty 317, .empty 64,
    .occupied 85 ⟨-126, 149, -75, 183⟩, .occupied 86 ⟨1215, 3378, -2253, 3463⟩, .empty 65,
    .empty 318, .empty 75, .empty 76,
    .occupied 87 ⟨-424, 273, 153, 430⟩, .empty 73, .occupied 88 ⟨-216, 11, 229, 267⟩,
    .empty 84, .empty 319, .occupied 89 ⟨424, -273, -153, 430⟩,
    .empty 85, .occupied 90 ⟨216, -11, -229, 267⟩, .empty 87]
  cuts := [
    ⟨14, 17, 57⟩, ⟨14, 32, 53⟩, ⟨17, 29, 51⟩,
    ⟨21, 22, 70⟩, ⟨21, 27, 68⟩, ⟨22, 34, 62⟩,
    ⟨27, 29, 81⟩, ⟨32, 34, 91⟩]
  joins := []
  roots := #[
    1, 6, 14, 17, 21, 22, 27, 29, 32, 34]

def mask06 : MaskData where
  patches := #[
    .empty 95, .occupied 91 ⟨-834, -221, -414, 740⟩, .empty 97,
    .occupied 92 ⟨-64, -113, -1, 110⟩, .empty 201, .empty 321,
    .occupied 93 ⟨834, 221, 414, 740⟩, .empty 128, .occupied 94 ⟨64, 113, 1, 110⟩,
    .empty 126, .empty 323, .empty 238,
    .empty 141, .empty 324, .empty 142,
    .occupied 95 ⟨-380, -2157, 397, 1766⟩, .occupied 96 ⟨0, -127, 224, 218⟩, .empty 260,
    .empty 153, .empty 157, .occupied 97 ⟨380, 2157, -397, 1766⟩,
    .empty 156, .empty 277, .occupied 98 ⟨0, 127, -224, 218⟩,
    .empty 165, .occupied 99 ⟨-1291, 261, 442, 1060⟩, .empty 325,
    .empty 167, .occupied 100 ⟨263, 597, 2033, 1645⟩, .empty 292,
    .occupied 101 ⟨1291, -261, -442, 1060⟩, .empty 179, .empty 178,
    .empty 326, .empty 303, .occupied 102 ⟨-263, -597, -2033, 1645⟩]
  cuts := [
    ⟨1, 3, 102⟩, ⟨1, 25, 103⟩, ⟨3, 15, 320⟩,
    ⟨6, 8, 124⟩, ⟨6, 30, 125⟩, ⟨8, 20, 322⟩,
    ⟨15, 16, 151⟩, ⟨16, 28, 152⟩, ⟨20, 23, 163⟩,
    ⟨23, 35, 164⟩, ⟨25, 28, 171⟩, ⟨30, 35, 183⟩]
  joins := []
  roots := #[
    1, 3, 6, 8, 15, 16, 20, 23, 25, 28, 30, 35]

def mask07 : MaskData where
  patches := #[
    .occupied 103 ⟨-2330, -1311, -3338, 3540⟩, .occupied 104 ⟨2330, 1311, 3338, 3540⟩, .occupied 105 ⟨-1140, -3437, 2246, 3518⟩,
    .occupied 106 ⟨1140, 3437, -2246, 3518⟩, .occupied 107 ⟨-3459, 2206, 1334, 3540⟩, .occupied 108 ⟨3459, -2206, -1334, 3540⟩]
  cuts := [
    ⟨0, 1, 327⟩, ⟨0, 2, 9⟩, ⟨0, 3, 22⟩,
    ⟨0, 4, 10⟩, ⟨0, 5, 13⟩, ⟨1, 2, 44⟩,
    ⟨1, 3, 33⟩, ⟨1, 4, 39⟩, ⟨1, 5, 34⟩,
    ⟨2, 3, 328⟩, ⟨2, 4, 51⟩, ⟨2, 5, 53⟩,
    ⟨3, 4, 68⟩, ⟨3, 5, 62⟩, ⟨4, 5, 329⟩]
  joins := []
  roots := #[
    0, 1, 2, 3, 4, 5]

def mask08 : MaskData where
  patches := #[
    .empty 330, .empty 331, .occupied 109 ⟨50, 168, -25, 135⟩,
    .empty 334, .empty 335, .empty 336,
    .empty 337, .empty 338, .empty 339,
    .empty 340, .empty 335, .empty 341,
    .occupied 110 ⟨1823, -290, -480, 1435⟩, .empty 345, .empty 346,
    .empty 347, .empty 335, .empty 348,
    .empty 349, .empty 350, .empty 351,
    .empty 352, .empty 335, .empty 353,
    .occupied 111 ⟨137, 11, -71, 131⟩, .empty 356, .occupied 112 ⟨23, 46, -17, 40⟩,
    .empty 358, .empty 335, .occupied 113 ⟨17, 23, -46, 40⟩,
    .empty 360, .empty 361, .empty 362,
    .empty 363, .empty 335, .empty 364,
    .empty 365, .empty 366, .empty 367,
    .empty 334, .empty 368, .empty 369,
    .empty 370, .empty 371, .empty 339,
    .occupied 114 ⟨-50, -168, 25, 135⟩, .empty 374, .empty 369,
    .empty 375, .empty 376, .empty 346,
    .empty 377, .empty 378, .empty 369,
    .empty 379, .occupied 115 ⟨-1823, 290, 480, 1435⟩, .empty 383,
    .empty 352, .empty 384, .empty 369,
    .empty 385, .empty 386, .empty 387,
    .empty 358, .empty 388, .empty 369,
    .empty 389, .occupied 116 ⟨-137, -11, 71, 131⟩, .empty 362,
    .occupied 117 ⟨-23, -46, 17, 40⟩, .occupied 118 ⟨-17, -23, 46, 40⟩, .empty 369,
    .empty 394, .empty 395, .empty 396,
    .empty 334, .empty 397, .empty 398,
    .empty 370, .empty 399, .empty 339,
    .occupied 119 ⟨347, -929, -308, 755⟩, .empty 397, .occupied 120 ⟨-247, -521, -1029, 871⟩,
    .occupied 121 ⟨84, -57, -20, 81⟩, .empty 403, .empty 346,
    .occupied 119 ⟨520, -1027, -249, 869⟩, .empty 397, .empty 404,
    .empty 405, .empty 406, .empty 407,
    .empty 352, .empty 397, .empty 408,
    .empty 409, .empty 410, .empty 411,
    .empty 358, .empty 397, .empty 412,
    .empty 413, .empty 414, .empty 362,
    .empty 415, .empty 397, .empty 416,
    .empty 394, .empty 331, .occupied 122 ⟨-347, 929, 308, 755⟩,
    .empty 334, .occupied 123 ⟨247, 521, 1029, 871⟩, .empty 418,
    .empty 419, .empty 399, .empty 339,
    .empty 420, .empty 421, .empty 418,
    .empty 422, .empty 423, .empty 346,
    .empty 424, .empty 425, .empty 418,
    .empty 426, .occupied 124 ⟨-84, 57, 20, 81⟩, .occupied 122 ⟨-520, 1027, 249, 869⟩,
    .empty 352, .empty 429, .empty 418,
    .empty 430, .empty 431, .empty 432,
    .empty 358, .empty 433, .empty 418,
    .empty 434, .empty 435, .empty 362,
    .empty 436, .empty 437, .empty 418,
    .empty 438, .empty 331, .empty 439,
    .empty 334, .empty 440, .empty 441,
    .empty 442, .empty 399, .empty 339,
    .empty 443, .empty 440, .occupied 120 ⟨-630, -869, -2726, 2181⟩,
    .empty 446, .empty 447, .empty 346,
    .empty 443, .empty 440, .empty 404,
    .empty 448, .occupied 125 ⟨-309, 57, -133, 282⟩, .empty 439,
    .empty 352, .empty 440, .occupied 126 ⟨-57, 20, -84, 81⟩,
    .empty 451, .empty 410, .empty 452,
    .empty 358, .empty 440, .occupied 127 ⟨10, 120, -263, 235⟩,
    .empty 453, .empty 454, .empty 362,
    .empty 455, .empty 440, .empty 456,
    .empty 394, .empty 457, .empty 458,
    .empty 334, .occupied 123 ⟨630, 869, 2726, 2181⟩, .empty 461,
    .empty 370, .empty 462, .empty 339,
    .empty 463, .empty 464, .empty 461,
    .occupied 128 ⟨309, -57, 133, 282⟩, .empty 466, .empty 346,
    .empty 463, .occupied 129 ⟨57, -20, 84, 81⟩, .empty 461,
    .empty 468, .empty 469, .empty 458,
    .empty 352, .empty 429, .empty 461,
    .empty 470, .empty 471, .empty 472,
    .empty 358, .empty 473, .empty 461,
    .empty 434, .empty 474, .empty 362,
    .empty 475, .occupied 130 ⟨-10, -120, 263, 235⟩, .empty 461]
  cuts := [
    ⟨2, 26, 332⟩, ⟨2, 110, 333⟩, ⟨12, 24, 342⟩,
    ⟨12, 84, 343⟩, ⟨12, 192, 344⟩, ⟨24, 26, 354⟩,
    ⟨24, 29, 355⟩, ⟨26, 29, 357⟩, ⟨29, 173, 359⟩,
    ⟨45, 69, 372⟩, ⟨45, 81, 373⟩, ⟨55, 67, 380⟩,
    ⟨55, 127, 381⟩, ⟨55, 163, 382⟩, ⟨67, 69, 390⟩,
    ⟨67, 70, 391⟩, ⟨69, 70, 392⟩, ⟨70, 214, 393⟩,
    ⟨81, 83, 400⟩, ⟨84, 87, 401⟩, ⟨84, 192, 402⟩,
    ⟨110, 112, 417⟩, ⟨127, 128, 427⟩, ⟨127, 163, 428⟩,
    ⟨155, 167, 444⟩, ⟨155, 173, 445⟩, ⟨163, 167, 449⟩,
    ⟨167, 173, 450⟩, ⟨184, 196, 459⟩, ⟨184, 214, 460⟩,
    ⟨192, 196, 465⟩, ⟨196, 214, 467⟩]
  joins := [
    ⟨81, 87, ⟨164, -361, -106, 285⟩⟩, ⟨83, 155, ⟨-106, -164, -361, 285⟩⟩,
    ⟨110, 128, ⟨-164, 361, 106, 285⟩⟩, ⟨112, 184, ⟨106, 164, 361, 285⟩⟩]
  roots := #[
    2, 12, 24, 26, 29, 45, 55, 67, 69, 70, 81, 83, 84, 110, 112, 127, 163, 167, 173, 192,
    196, 214]

def mask09 : MaskData where
  patches := #[
    .empty 476, .empty 59, .empty 1,
    .empty 60, .occupied 131 ⟨1441, 3529, -2397, 3721⟩, .empty 35,
    .empty 477, .empty 478, .empty 48,
    .empty 7, .empty 8, .occupied 132 ⟨-1441, -3529, 2397, 3721⟩,
    .empty 11, .occupied 133 ⟨-11, -229, -216, 267⟩, .occupied 134 ⟨3378, -2253, -1215, 3463⟩,
    .empty 14, .empty 479, .empty 16,
    .occupied 135 ⟨11, 229, 216, 267⟩, .empty 17, .empty 40,
    .occupied 136 ⟨-3378, 2253, 1215, 3463⟩, .empty 19, .empty 480,
    .empty 20, .occupied 137 ⟨-273, -153, -424, 430⟩, .empty 56,
    .occupied 138 ⟨-149, 75, -126, 183⟩, .empty 481, .empty 23,
    .occupied 139 ⟨273, 153, 424, 430⟩, .empty 24, .occupied 140 ⟨149, -75, 126, 183⟩,
    .empty 25, .empty 26, .empty 482]
  cuts := [
    ⟨13, 14, 89⟩, ⟨13, 25, 12⟩, ⟨14, 32, 52⟩,
    ⟨18, 21, 79⟩, ⟨18, 30, 38⟩, ⟨21, 27, 67⟩,
    ⟨25, 27, 21⟩, ⟨30, 32, 43⟩]
  joins := []
  roots := #[
    4, 11, 13, 14, 18, 21, 25, 27, 30, 32]

def mask10 : MaskData where
  patches := #[
    .occupied 141 ⟨2033, -263, -597, 1645⟩, .empty 96, .occupied 142 ⟨442, 1291, -261, 1060⟩,
    .empty 98, .empty 335, .empty 100,
    .empty 101, .occupied 143 ⟨-2033, 263, 597, 1645⟩, .empty 129,
    .occupied 144 ⟨-442, -1291, 261, 1060⟩, .empty 104, .empty 369,
    .empty 485, .empty 106, .empty 132,
    .occupied 145 ⟨414, -834, -221, 740⟩, .empty 397, .occupied 146 ⟨1, -64, -113, 110⟩,
    .empty 110, .empty 486, .occupied 147 ⟨-414, 834, 221, 740⟩,
    .empty 112, .occupied 148 ⟨-1, 64, 113, 110⟩, .empty 418,
    .empty 115, .occupied 149 ⟨-224, 0, -127, 218⟩, .empty 487,
    .empty 117, .empty 440, .occupied 150 ⟨-397, -380, -2157, 1766⟩,
    .occupied 151 ⟨224, 0, 127, 218⟩, .empty 121, .empty 138,
    .empty 488, .occupied 152 ⟨397, 380, 2157, 1766⟩, .empty 461]
  cuts := [
    ⟨0, 2, 124⟩, ⟨0, 30, 483⟩, ⟨2, 20, 154⟩,
    ⟨7, 9, 102⟩, ⟨7, 25, 484⟩, ⟨9, 15, 144⟩,
    ⟨15, 17, 184⟩, ⟨17, 29, 185⟩, ⟨20, 22, 172⟩,
    ⟨22, 34, 173⟩, ⟨25, 29, 116⟩, ⟨30, 34, 137⟩]
  joins := []
  roots := #[
    0, 2, 7, 9, 15, 17, 20, 22, 25, 29, 30, 34]

def mask11 : MaskData where
  patches := #[
    .occupied 153 ⟨1334, 3459, -2206, 3540⟩, .occupied 154 ⟨-1334, -3459, 2206, 3540⟩, .occupied 155 ⟨3338, -2330, -1311, 3540⟩,
    .occupied 156 ⟨-3338, 2330, 1311, 3540⟩, .occupied 157 ⟨-2246, -1140, -3437, 3518⟩, .occupied 158 ⟨2246, 1140, 3437, 3518⟩]
  cuts := [
    ⟨0, 1, 489⟩, ⟨0, 2, 86⟩, ⟨0, 3, 29⟩,
    ⟨0, 4, 61⟩, ⟨0, 5, 30⟩, ⟨1, 2, 4⟩,
    ⟨1, 3, 77⟩, ⟨1, 4, 5⟩, ⟨1, 5, 50⟩,
    ⟨2, 3, 490⟩, ⟨2, 4, 12⟩, ⟨2, 5, 52⟩,
    ⟨3, 4, 67⟩, ⟨3, 5, 38⟩, ⟨4, 5, 491⟩]
  joins := []
  roots := #[
    0, 1, 2, 3, 4, 5]

def mask12 : MaskData where
  patches := #[
    .empty 492, .empty 198, .occupied 159 ⟨597, 2033, -263, 1645⟩,
    .empty 334, .occupied 160 ⟨261, 442, 1291, 1060⟩, .empty 202,
    .empty 203, .empty 493, .empty 339,
    .occupied 161 ⟨-597, -2033, 263, 1645⟩, .empty 241, .occupied 162 ⟨-261, -442, -1291, 1060⟩,
    .occupied 163 ⟨2157, -397, -380, 1766⟩, .empty 212, .empty 346,
    .occupied 164 ⟨127, -224, 0, 218⟩, .empty 246, .empty 215,
    .empty 216, .occupied 165 ⟨-2157, 397, 380, 1766⟩, .occupied 166 ⟨-127, 224, 0, 218⟩,
    .empty 352, .empty 496, .empty 221,
    .occupied 167 ⟨113, 1, -64, 110⟩, .empty 223, .empty 497,
    .empty 358, .empty 253, .occupied 168 ⟨221, 414, -834, 740⟩,
    .empty 227, .occupied 169 ⟨-113, -1, 64, 110⟩, .empty 362,
    .empty 498, .occupied 170 ⟨-221, -414, 834, 740⟩, .empty 231]
  cuts := [
    ⟨2, 4, 235⟩, ⟨2, 20, 274⟩, ⟨4, 34, 291⟩,
    ⟨9, 11, 208⟩, ⟨9, 15, 263⟩, ⟨11, 29, 306⟩,
    ⟨12, 15, 265⟩, ⟨12, 24, 494⟩, ⟨19, 20, 283⟩,
    ⟨19, 31, 495⟩, ⟨24, 29, 310⟩, ⟨31, 34, 300⟩]
  joins := []
  roots := #[
    2, 4, 9, 11, 12, 15, 19, 20, 24, 29, 31, 34]

def mask13 : MaskData where
  patches := #[
    .occupied 171 ⟨2206, 1334, 3459, 3540⟩, .occupied 172 ⟨-2206, -1334, -3459, 3540⟩, .occupied 173 ⟨3437, -2246, -1140, 3518⟩,
    .occupied 174 ⟨-3437, 2246, 1140, 3518⟩, .occupied 175 ⟨1311, 3338, -2330, 3540⟩, .occupied 176 ⟨-1311, -3338, 2330, 3540⟩]
  cuts := [
    ⟨0, 1, 499⟩, ⟨0, 2, 43⟩, ⟨0, 3, 79⟩,
    ⟨0, 4, 28⟩, ⟨0, 5, 80⟩, ⟨1, 2, 89⟩,
    ⟨1, 3, 21⟩, ⟨1, 4, 90⟩, ⟨1, 5, 3⟩,
    ⟨2, 3, 500⟩, ⟨2, 4, 91⟩, ⟨2, 5, 57⟩,
    ⟨3, 4, 70⟩, ⟨3, 5, 81⟩, ⟨4, 5, 501⟩]
  joins := []
  roots := #[
    0, 1, 2, 3, 4, 5]

def mask14 : MaskData where
  patches := #[
    .occupied 177 ⟨2238, -301, -470, 1850⟩, .occupied 178 ⟨-2238, 301, 470, 1850⟩, .occupied 179 ⟨470, 2238, -301, 1850⟩,
    .occupied 180 ⟨-470, -2238, 301, 1850⟩, .occupied 181 ⟨301, 470, 2238, 1850⟩, .occupied 182 ⟨-301, -470, -2238, 1850⟩]
  cuts := [
    ⟨0, 1, 502⟩, ⟨0, 2, 124⟩, ⟨0, 3, 182⟩,
    ⟨0, 4, 137⟩, ⟨0, 5, 183⟩, ⟨1, 2, 170⟩,
    ⟨1, 3, 102⟩, ⟨1, 4, 171⟩, ⟨1, 5, 116⟩,
    ⟨2, 3, 503⟩, ⟨2, 4, 172⟩, ⟨2, 5, 163⟩,
    ⟨3, 4, 151⟩, ⟨3, 5, 184⟩, ⟨4, 5, 504⟩]
  joins := []
  roots := #[
    0, 1, 2, 3, 4, 5]

def mask15 : MaskData where
  patches := #[
    .occupied 183 ⟨0, 0, 0, 1⟩]
  cuts := []
  joins := []
  roots := #[
    0]

def maskTable : Array MaskData := #[
  mask01, mask02, mask03, mask04, mask05, mask06, mask07, mask08,
  mask09, mask10, mask11, mask12, mask13, mask14, mask15]

end CubeRegions.Four.Certificate
