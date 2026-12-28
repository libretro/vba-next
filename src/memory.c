#include <stdio.h>
#include <time.h>
#include <stdlib.h>
#include <string.h>

#include "gba.h"
#include "globals.h"
#include "memory.h"
#include "port.h"
#include "system.h"

/*============================================================
	UTIL
============================================================ */

/* Not endian safe, but VBA itself doesn't seem to care */
void utilWriteIntMem(uint8_t **data, int val)
{
	memcpy(*data, &val, sizeof(int));
	*data += sizeof(int);
}

void utilWriteMem(uint8_t **data, const void *in_data, unsigned size)
{
	memcpy(*data, in_data, size);
	*data += size;
}

void utilWriteDataMem(uint8_t **data, variable_desc *desc)
{
	while (desc->address) 
	{
		utilWriteMem(data, desc->address, desc->size);
		desc++;
	}
}

unsigned utilDataSize(const variable_desc *desc)
{
	unsigned size = 0;
	for (; desc->address; desc++)
		size += desc->size;
	return size;
}

int utilRange(int value, int least, int most)
{
	return (value < least) ? least : (value > most) ? most : value;
}

int utilReadIntMem(const uint8_t **data)
{
	int res;

	memcpy(&res, *data, sizeof(int));
	*data += sizeof(int);
	return res;
}

void utilReadMem(void *buf, const uint8_t **data, unsigned size)
{
	memcpy(buf, *data, size);
	*data += size;
}

void utilReadDataMem(const uint8_t **data, variable_desc *desc)
{
	while (desc->address)
	{
		utilReadMem(desc->address, data, desc->size);
		/* These are bool, which can only be 0 or 1. */
		if (desc->size == 1)
			*(uint8_t *)desc->address = *(uint8_t *)desc->address != 0;
		desc++;
	}
}

/*============================================================
	FLASH
============================================================ */


#define FLASH_READ_ARRAY         0
#define FLASH_CMD_1              1
#define FLASH_CMD_2              2
#define FLASH_AUTOSELECT         3
#define FLASH_CMD_3              4
#define FLASH_CMD_4              5
#define FLASH_CMD_5              6
#define FLASH_ERASE_COMPLETE     7
#define FLASH_PROGRAM            8
#define FLASH_SETBANK            9

extern uint8_t libretro_save_buf[0x20000 + 0x2000];
uint8_t *flashSaveMemory = libretro_save_buf;

int flashState = FLASH_READ_ARRAY;
int flashReadState = FLASH_READ_ARRAY;
int flashSize = 0x10000;
int flashDeviceID = 0x1b;
int flashManufacturerID = 0x32;
int flashBank = 0;

static variable_desc flashSaveData3[] = {
  { &flashState, sizeof(int) },
  { &flashReadState, sizeof(int) },
  { &flashSize, sizeof(int) },
  { &flashBank, sizeof(int) },
  { NULL, 0x20000 },  /* .address populated in flashInit (flashSaveMemory non-constant at file scope) */
  { NULL, 0 }
};

void flashInit (void)
{
	flashSaveData3[4].address = flashSaveMemory;
	memset(flashSaveMemory, 0xff, 0x20000);
}

void flashReset(void)
{
	flashState = FLASH_READ_ARRAY;
	flashReadState = FLASH_READ_ARRAY;
	flashBank = 0;
}

void flashSaveGameMem(uint8_t **data)
{
	utilWriteDataMem(data, flashSaveData3);
}

void flashReadGameMem(const uint8_t **data, int version)
{
	(void)version;
	utilReadDataMem(data, flashSaveData3);
	flashBank &= 1;
	if (flashSize != 0x10000 && flashSize != 0x20000)
		flashSize = 0x10000;
}

unsigned flashStateSize(void)
{
	return utilDataSize(flashSaveData3);
}

void flashSetSize(int size)
{
	if(size == 0x10000)
   {
		flashDeviceID = 0x1b;
		flashManufacturerID = 0x32;
	}
   else
   {
		flashDeviceID = 0x13; /*0x09; */
		flashManufacturerID = 0x62; /*0xc2; */
	}
	/* Added to make 64k saves compatible with 128k ones */
	/* (allow wrongfuly set 64k saves to work for Pokemon games) */
	if ((size == 0x20000) && (flashSize == 0x10000))
		memcpy((uint8_t *)(flashSaveMemory+0x10000), (uint8_t *)(flashSaveMemory), 0x10000);
	flashSize = size;
}

uint8_t flashRead(uint32_t address)
{
	address &= 0xFFFF;

	switch(flashReadState)
   {
      case FLASH_READ_ARRAY:
         return flashSaveMemory[(flashBank << 16) + address];
      case FLASH_AUTOSELECT:
         switch(address & 0xFF)
         {
            case 0:
               /* manufacturer ID */
               return flashManufacturerID;
            case 1:
               /* device ID */
               return flashDeviceID;
         }
         break;
      case FLASH_ERASE_COMPLETE:
         flashState = FLASH_READ_ARRAY;
         flashReadState = FLASH_READ_ARRAY;
         return 0xFF;
   }
	return 0;
}

void flashSaveDecide(uint32_t address, uint8_t byte)
{
	if(address == 0x0e005555)
   {
		saveType = 2;
		cpuSaveGameFunc = flashWrite;
	}
   else
   {
		saveType = 1;
		cpuSaveGameFunc = sramWrite;
	}

	(*cpuSaveGameFunc)(address, byte);
}

void flashDelayedWrite(uint32_t address, uint8_t byte)
{
  saveType = 2;
  cpuSaveGameFunc = flashWrite;
  flashWrite(address, byte);
}

void flashWrite(uint32_t address, uint8_t byte)
{
	address &= 0xFFFF;
	switch(flashState)
   {
      case FLASH_READ_ARRAY:
         if(address == 0x5555 && byte == 0xAA)
            flashState = FLASH_CMD_1;
         break;
      case FLASH_CMD_1:
         if(address == 0x2AAA && byte == 0x55)
            flashState = FLASH_CMD_2;
         else
            flashState = FLASH_READ_ARRAY;
         break;
      case FLASH_CMD_2:
         if(address == 0x5555)
         {
            if(byte == 0x90)
            {
               flashState = FLASH_AUTOSELECT;
               flashReadState = FLASH_AUTOSELECT;
            }
            else if(byte == 0x80)
               flashState = FLASH_CMD_3;
            else if(byte == 0xF0)
            {
               flashState = FLASH_READ_ARRAY;
               flashReadState = FLASH_READ_ARRAY;
            }
            else if(byte == 0xA0)
               flashState = FLASH_PROGRAM;
            else if(byte == 0xB0 && flashSize == 0x20000)
               flashState = FLASH_SETBANK;
            else
            {
               flashState = FLASH_READ_ARRAY;
               flashReadState = FLASH_READ_ARRAY;
            }
         }
         else
         {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         }
         break;
      case FLASH_CMD_3:
         if(address == 0x5555 && byte == 0xAA) {
            flashState = FLASH_CMD_4;
         } else {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         }
         break;
      case FLASH_CMD_4:
         if(address == 0x2AAA && byte == 0x55) {
            flashState = FLASH_CMD_5;
         } else {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         }
         break;
      case FLASH_CMD_5:
         if(byte == 0x30) {
            /* SECTOR ERASE */
            memset(&flashSaveMemory[(flashBank << 16) + (address & 0xF000)],
                  0xff,
                  0x1000);
            flashReadState = FLASH_ERASE_COMPLETE;
         } else if(byte == 0x10) {
            /* CHIP ERASE */
            memset(flashSaveMemory, 0xff, flashSize);
            flashReadState = FLASH_ERASE_COMPLETE;
         } else {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         }
         break;
      case FLASH_AUTOSELECT:
         if(byte == 0xF0) {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         } else if(address == 0x5555 && byte == 0xAA)
            flashState = FLASH_CMD_1;
         else {
            flashState = FLASH_READ_ARRAY;
            flashReadState = FLASH_READ_ARRAY;
         }
         break;
      case FLASH_PROGRAM:
         flashSaveMemory[(flashBank<<16)+address] = byte;
         flashState = FLASH_READ_ARRAY;
         flashReadState = FLASH_READ_ARRAY;
         break;
      case FLASH_SETBANK:
         if(address == 0)
            flashBank   = (byte & 1);
         flashState     = FLASH_READ_ARRAY;
         flashReadState = FLASH_READ_ARRAY;
         break;
   }
}

/*============================================================
	EEPROM
============================================================ */
int eepromMode = EEPROM_IDLE;
int eepromByte = 0;
int eepromBits = 0;
int eepromAddress = 0;

/* Workaround for broken-by-design GBA save semantics. */
extern uint8_t libretro_save_buf[0x20000 + 0x2000];
uint8_t *eepromData = libretro_save_buf + 0x20000;

uint8_t eepromBuffer[16];
bool eepromInUse = false;
int eepromSize = 512;

/* v11 layout: eepromData is only saved by the explicit utilWriteMem call
 * below; the embedded {&eepromData[0], 512} field from the old layout was
 * redundant — it duplicated the first 512 bytes that the 0x2000-byte
 * trailing write already covered. */
variable_desc eepromSaveData[] = {
  { &eepromMode, sizeof(int) },
  { &eepromByte, sizeof(int) },
  { &eepromBits , sizeof(int) },
  { &eepromAddress , sizeof(int) },
  { &eepromInUse, sizeof(bool) },
  { &eepromBuffer[0], 16 },
  { NULL, 0 }
};

/* v10 layout: kept for backward-compatible loading of older save states. */
static variable_desc eepromSaveData_v10[] = {
  { &eepromMode, sizeof(int) },
  { &eepromByte, sizeof(int) },
  { &eepromBits , sizeof(int) },
  { &eepromAddress , sizeof(int) },
  { &eepromInUse, sizeof(bool) },
  { NULL, 512 },  /* .address populated in eepromInit (eepromData non-constant at file scope) */
  { &eepromBuffer[0], 16 },
  { NULL, 0 }
};

void eepromInit (void)
{
	eepromSaveData_v10[5].address = eepromData;
	memset(eepromData, 255, 0x2000);
}

void eepromReset (void)
{
	eepromMode = EEPROM_IDLE;
	eepromByte = 0;
	eepromBits = 0;
	eepromAddress = 0;
	eepromInUse = false;
	eepromSize = 512;
}

void eepromSaveGameMem(uint8_t **data)
{
	utilWriteDataMem(data, eepromSaveData);
	utilWriteIntMem(data, eepromSize);
	utilWriteMem(data, eepromData, 0x2000);
}

void eepromReadGameMem(const uint8_t **data, int version)
{
	if (version < SAVE_GAME_VERSION_11)
		utilReadDataMem(data, eepromSaveData_v10);
	else
		utilReadDataMem(data, eepromSaveData);
	eepromSize = utilReadIntMem(data);
	utilReadMem(eepromData, data, 0x2000);
	eepromSize = (eepromSize == 0x2000) ? 0x2000 : 512;
	eepromAddress &= 0x3FF;
	eepromByte = utilRange(eepromByte, 0, 8);
	/* The last bit of data is the 64th one. */
	if (eepromMode == EEPROM_READDATA2)
	{
		eepromBits = utilRange(eepromBits, 0, 0x3F);
		eepromByte = eepromBits >> 3;
	}
}

unsigned eepromStateSize(int version)
{
	return utilDataSize((version < SAVE_GAME_VERSION_11) ?
		eepromSaveData_v10 : eepromSaveData) + sizeof(int) + 0x2000;
}

int eepromRead (void)
{
	switch(eepromMode)
   {
      case EEPROM_IDLE:
      case EEPROM_READADDRESS:
      case EEPROM_WRITEDATA:
         return 1;
      case EEPROM_READDATA:
         eepromBits++;
         if(eepromBits == 4)
         {
            eepromMode = EEPROM_READDATA2;
            eepromBits = 0;
            eepromByte = 0;
         }
         return 0;
      case EEPROM_READDATA2:
         {
            int data = 0;
            int address = eepromAddress << 3;
            int mask = 1 << (7 - (eepromBits & 7));
            data = (eepromData[address+eepromByte] & mask) ? 1 : 0;
            eepromBits++;
            if((eepromBits & 7) == 0)
               eepromByte++;
            if(eepromBits == 0x40)
               eepromMode = EEPROM_IDLE;
            return data;
         }
      default:
         break;
   }

   return 0;
}

void eepromWrite(uint8_t value)
{
   int bit;
   if(cpuDmaCount == 0)
      return;
   bit = value & 1;
   switch(eepromMode)
   {
      case EEPROM_IDLE:
         eepromByte = 0;
         eepromBits = 1;
         eepromBuffer[eepromByte] = bit;
         eepromMode = EEPROM_READADDRESS;
         break;
      case EEPROM_READADDRESS:
         /* A transfer of another length has more bits than there is place for. */
         eepromBuffer[eepromByte & 15] <<= 1;
         eepromBuffer[eepromByte & 15] |= bit;
         eepromBits++;
         if((eepromBits & 7) == 0) {
            eepromByte++;
         }
         if(cpuDmaCount == 0x11 || cpuDmaCount == 0x51) {
            if(eepromBits == 0x11) {
               eepromInUse = true;
               eepromSize = 0x2000;
               /* Only 10 of the 14 bits matter: it has 1024 blocks. */
               eepromAddress = ((eepromBuffer[0] & 0x03) << 8) |
                  ((eepromBuffer[1] & 0xFF));
               if(!(eepromBuffer[0] & 0x40)) {
                  eepromBuffer[0] = bit;
                  eepromBits = 1;
                  eepromByte = 0;
                  eepromMode = EEPROM_WRITEDATA;
               } else {
                  eepromMode = EEPROM_READDATA;
                  eepromByte = 0;
                  eepromBits = 0;
               }
            }
         }
         else
         {
            if(eepromBits == 9)
            {
               eepromInUse = true;
               eepromAddress = (eepromBuffer[0] & 0x3F);
               if(!(eepromBuffer[0] & 0x40))
               {
                  eepromBuffer[0] = bit;
                  eepromBits = 1;
                  eepromByte = 0;
                  eepromMode = EEPROM_WRITEDATA;
               }
               else
               {
                  eepromMode = EEPROM_READDATA;
                  eepromByte = 0;
                  eepromBits = 0;
               }
            }
         }
         break;
      case EEPROM_READDATA:
      case EEPROM_READDATA2:
         /* should we reset here? */
         eepromMode = EEPROM_IDLE;
         break;
      case EEPROM_WRITEDATA:
         eepromBuffer[eepromByte] <<= 1;
         eepromBuffer[eepromByte] |= bit;
         eepromBits++;
         if((eepromBits & 7) == 0)
            eepromByte++;
         if(eepromBits == 0x40)
         {
            int i;
            eepromInUse = true;
            /* write data; */
            for(i = 0; i < 8; i++)
               eepromData[(eepromAddress << 3) + i] = eepromBuffer[i];
         }
         else if(eepromBits == 0x41)
         {
            eepromMode = EEPROM_IDLE;
            eepromByte = 0;
            eepromBits = 0;
         }
         break;
   }
}

/*============================================================
	SRAM
============================================================ */

void sramDelayedWrite(uint32_t address, uint8_t byte)
{
	saveType = 1;
	cpuSaveGameFunc = sramWrite;
	sramWrite(address, byte);
}

void sramWrite(uint32_t address, uint8_t byte)
{
	flashSaveMemory[address & 0xFFFF] = byte;
}

/*============================================================
	GYRO
============================================================ */

#if USE_MOTION_SENSOR
static uint16_t gyro_data[3];

static void gyroWritePins(unsigned pins)
{
   if (!hardware.readWrite) return;

   /* C89 has no references; operate on the slot directly. */
   gyro_data[0] &= hardware.direction;
   hardware.pinState = gyro_data[0] | (pins & ~hardware.direction & 0xF);
   gyro_data[0] = hardware.pinState;
}

static void gyroReadPins(void)
{
   /* Normalize to ~12 bits, focused on 0x6C0 */
	if (hardware.pinState & 1)
		hardware.gyroSample = (systemGetGyroZ() >> 21) + 0x6C0; /* Crop off an extra bit so that we can't go negative */

	if (hardware.gyroEdge && !(hardware.pinState & 2))
   {
		/* Write bit on falling edge */
		unsigned bit = hardware.gyroSample >> 15;
		hardware.gyroSample <<= 1;
		gyroWritePins(bit << 2);
	}

	hardware.gyroEdge = !!(hardware.pinState & 2);
}

bool gyroWrite(uint32_t address, uint16_t value)
{
   switch (address)
   {
      case 0x80000c4:
         hardware.pinState &= ~hardware.direction;
         hardware.pinState |= value;
         gyroReadPins();
         break;
      case 0x80000c6:
         hardware.direction = value;
         break;
      case 0x80000c8:
         hardware.readWrite = value;
         break;
      default:
         break;
   }
   if (hardware.readWrite)
   {
      gyro_data[0] &= ~hardware.direction;
      gyro_data[0] |= hardware.pinState;
   }
   else
      gyro_data[0] = 0;
   return true;
}

uint16_t gyroRead(uint32_t address)
{
	return gyro_data[(address - 0x80000c4) >> 1];
}
#endif

/*============================================================
	RTC
============================================================ */

#define IDLE		0
#define COMMAND	1
#define DATA		2
#define READDATA	3

typedef struct
{
	uint8_t byte0;
	uint8_t byte1;
	uint8_t byte2;
	uint8_t command;
	int dataLen;
	int bits;
	int state;
	uint8_t data[12];
	/* reserved variables for future */
	uint8_t reserved[12];
	bool reserved2;
	uint32_t reserved3;
} RTCCLOCKDATA;

static RTCCLOCKDATA rtcClockData;
static bool rtcEnabled = false;

void rtcEnable(bool e)
{
	rtcEnabled = e;
}

uint16_t rtcRead(uint32_t address)
{
   if(rtcEnabled)
   {
      switch(address)
      {
         case 0x80000c8:
            return rtcClockData.byte2;
         case 0x80000c6:
            return rtcClockData.byte1;
         case 0x80000c4:
            return rtcClockData.byte0;
      }
   }

   return READ16LE((&rom[address & 0x1FFFFFE]));
}

static uint8_t toBCD(uint8_t value)
{
	int l;
	int h;
	value = value % 100;
	l = value % 10;
	h = value / 10;
	return h * 16 + l;
};

bool rtcWrite(uint32_t address, uint16_t value)
{
   if(!rtcEnabled)
      return false;

   if(address == 0x80000c8)
      rtcClockData.byte2 = (uint8_t)value; /* enable ? */
   else if(address == 0x80000c6)
      rtcClockData.byte1 = (uint8_t)value; /* read/write */
   else if(address == 0x80000c4)
   {
      if(rtcClockData.byte2 & 1)
      {
         if(rtcClockData.state == IDLE && rtcClockData.byte0 == 1 && value == 5)
         {
            rtcClockData.state = COMMAND;
            rtcClockData.bits = 0;
            rtcClockData.command = 0;
         }
         else if(!(rtcClockData.byte0 & 1) && (value & 1))
         {
            /* bit transfer */
            rtcClockData.byte0 = (uint8_t)value;
            switch(rtcClockData.state)
            {
               case COMMAND:
                  rtcClockData.command |= ((value & 2) >> 1) << (7-rtcClockData.bits);
                  rtcClockData.bits++;
                  if(rtcClockData.bits == 8)
                  {
                     rtcClockData.bits = 0;
                     switch(rtcClockData.command)
                     {
                        case 0x60:
                           /* not sure what this command does but it doesn't take parameters */
                           /* maybe it is a reset or stop */
                           rtcClockData.state = IDLE;
                           rtcClockData.bits = 0;
                           break;
                        case 0x62:
                           /* this sets the control state but not sure what those values are */
                           rtcClockData.state = READDATA;
                           rtcClockData.dataLen = 1;
                           break;
                        case 0x63:
                           rtcClockData.dataLen = 1;
                           rtcClockData.data[0] = 0x40;
                           rtcClockData.state = DATA;
                           break;
                        case 0x64:
                           break;
                        case 0x65:
                           {
                              struct tm *newtime;
                              time_t long_time;

                              time( &long_time );                /* Get time as long integer. */
                              newtime = localtime( &long_time ); /* Convert to local time. */

                              rtcClockData.dataLen = 7;
                              rtcClockData.data[0] = toBCD(newtime->tm_year);
                              rtcClockData.data[1] = toBCD(newtime->tm_mon+1);
                              rtcClockData.data[2] = toBCD(newtime->tm_mday);
                              rtcClockData.data[3] = toBCD(newtime->tm_wday);
                              rtcClockData.data[4] = toBCD(newtime->tm_hour);
                              rtcClockData.data[5] = toBCD(newtime->tm_min);
                              rtcClockData.data[6] = toBCD(newtime->tm_sec);
                              rtcClockData.state = DATA;
                           }
                           break;
                        case 0x67:
                           {
                              struct tm *newtime;
                              time_t long_time;

                              time( &long_time );                /* Get time as long integer. */
                              newtime = localtime( &long_time ); /* Convert to local time. */

                              rtcClockData.dataLen = 3;
                              rtcClockData.data[0] = toBCD(newtime->tm_hour);
                              rtcClockData.data[1] = toBCD(newtime->tm_min);
                              rtcClockData.data[2] = toBCD(newtime->tm_sec);
                              rtcClockData.state = DATA;
                           }
                           break;
                        default:
                           systemMessage("Unknown RTC command %02x", rtcClockData.command);
                           rtcClockData.state = IDLE;
                           break;
                     }
                  }
                  break;
               case DATA:
                  if(rtcClockData.byte1 & 2)
                  {
                  }
                  else
                  {
                     rtcClockData.byte0 = (rtcClockData.byte0 & ~2) |
                        ((rtcClockData.data[rtcClockData.bits >> 3] >>
                          (rtcClockData.bits & 7)) & 1)*2;
                     rtcClockData.bits++;
                     if(rtcClockData.bits == 8*rtcClockData.dataLen)
                     {
                        rtcClockData.bits = 0;
                        rtcClockData.state = IDLE;
                     }
                  }
                  break;
               case READDATA:
                  if(!(rtcClockData.byte1 & 2)) { }
                  else
                  {
                     rtcClockData.data[rtcClockData.bits >> 3] =
                        (rtcClockData.data[rtcClockData.bits >> 3] >> 1) |
                        ((value << 6) & 128);
                     rtcClockData.bits++;
                     if(rtcClockData.bits == 8*rtcClockData.dataLen)
                     {
                        rtcClockData.bits = 0;
                        rtcClockData.state = IDLE;
                     }
                  }
                  break;
               default:
                  break;
            }
         }
         else
            rtcClockData.byte0 = (uint8_t)value;
      }
   }
   return true;
}

void rtcReset (void)
{
	memset(&rtcClockData, 0, sizeof(rtcClockData));

	rtcClockData.byte0 = 0;
	rtcClockData.byte1 = 0;
	rtcClockData.byte2 = 0;
	rtcClockData.command = 0;
	rtcClockData.dataLen = 0;
	rtcClockData.bits = 0;
	rtcClockData.state = IDLE;
}

void rtcSaveGameMem(uint8_t **data)
{
	utilWriteMem(data, &rtcClockData, sizeof(rtcClockData));
}

void rtcReadGameMem(const uint8_t **data)
{
	utilReadMem(&rtcClockData, data, sizeof(rtcClockData));
	rtcClockData.dataLen = utilRange(rtcClockData.dataLen, 0,
		sizeof(rtcClockData.data));
	/* It is over when it gets to the end, so it can not start there. */
	if (rtcClockData.bits < 0 || rtcClockData.bits >=
		((rtcClockData.state == COMMAND) ? 8 : 8 * rtcClockData.dataLen))
	{
		rtcClockData.bits = 0;
		rtcClockData.state = IDLE;
	}
}

unsigned rtcStateSize(void)
{
	return sizeof(rtcClockData);
}

